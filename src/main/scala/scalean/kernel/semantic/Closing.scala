package scalean.kernel.semantic

import scala.collection.mutable

import scalean.kernel.term.{Abstraction, Code}
import scalean.util.IdentityKey

/**
 * One closing of a value over a variable (`Closure.over`): code over a frame of captures and an
 * argument, which reads the argument where the value reads the variable.
 *
 * A part of the value mentions the variable when its newest free variable is that variable or a
 * newer one. Such a part becomes code that builds it again from its children, its occurrences of
 * the variable read the argument, and every other part is captured as it is, evaluated or not. A
 * closure inside such a part keeps its own code, its captures made in the new frame.
 *
 * The tables belong to this closing and are dropped with it. `captured` numbers the parts captured,
 * by identity; `readers` counts, for each part that mentions the variable, the parts that read it,
 * and `built` lists those parts with every part before the parts that read it. A part read more
 * than once is bound once, by a share, before the body, so that the code is as shared as the
 * value and its size is that of the part of the value that mentions the variable: without the
 * tables, a value that shares parts would be closed once per path.
 */
final private class Closing(variable: Variable, root: Thunk)(using Evaluator) {
  private val captured = mutable.LinkedHashMap.empty[IdentityKey[Thunk], Thunk]
  private val readers = mutable.HashMap.empty[IdentityKey[Thunk], Int]
  private val built = mutable.ArrayBuffer.empty[Thunk]

  survey(root)

  private val captures = captured.values.toVector
  private val slots = captured.keys.zipWithIndex.toMap
  private val argument = captures.size
  private val shared = built.filter(part => readers(IdentityKey(part)) > 1).toVector
  private val shareSlots = shared.zipWithIndex.map((part, index) => IdentityKey(part) -> (argument + 1 + index)).toMap

  /** The closure: the shared parts bound in the order they were met, then the root. */
  val closure: Closure = {
    val body = shared.foldRight(code(root))((part, inner) => Code.Share(construction(part.node), inner))
    Closure(Abstraction(Vector.tabulate(argument)(Code.Slot(_)), body), captures)
  }

  private enum Role {
    case Captured, Argument, Built
  }

  private def role(part: Thunk): Role = {
    if !part.newestVariable.exists(newest => newest == variable || newest.isOpenedAfter(variable)) then Role.Captured
    else {
      part.node match {
        case Node.Free(found) => if found == variable then Role.Argument else Role.Captured
        case _ => Role.Built
      }
    }
  }

  private def survey(part: Thunk): Unit = role(part) match {
    case Role.Captured => captured.getOrElseUpdate(IdentityKey(part), part): Unit
    case Role.Argument => ()
    case Role.Built => {
      val key = IdentityKey(part)
      val count = readers.getOrElse(key, 0)
      readers.update(key, count + 1)
      if count == 0 then {
        children(part.node).foreach(survey)
        built += part
      }
    }
  }

  private def children(node: Node): Vector[Thunk] = node match {
    case Node.Application(function, argument) => Vector(function, argument)
    case Node.Lambda(_, domain, body, _) => domain +: body.captures
    case Node.Pi(_, domain, body, _) => domain +: body.captures
    case Node.Let(_, tpe, value, body) => Vector(tpe, value) ++ body.captures
    case Node.Projection(_, _, struct) => Vector(struct)
    case Node.Sort(_) | Node.Constant(_, _) | Node.Lit(_) | Node.Free(_) => Vector.empty
  }

  /** The code that reads `part` in the new frame. */
  private def code(part: Thunk): Code = role(part) match {
    case Role.Captured => Code.Slot(slots(IdentityKey(part)))
    case Role.Argument => Code.Slot(argument)
    case Role.Built => shareSlots.get(IdentityKey(part)).fold(construction(part.node))(Code.Slot(_))
  }

  /** The code that builds a part that mentions the variable from the codes of its children. */
  private def construction(node: Node): Code = node match {
    case Node.Application(function, argument) => Code.Application(code(function), code(argument))
    case Node.Lambda(name, domain, body, info) => Code.Lambda(name, code(domain), reclosed(body), info)
    case Node.Pi(name, domain, body, info) => Code.Pi(name, code(domain), reclosed(body), info)
    case Node.Let(name, tpe, value, body) => Code.Let(name, code(tpe), code(value), reclosed(body))
    case Node.Projection(structure, field, struct) => Code.Projection(structure, field, code(struct))
    case Node.Sort(_) | Node.Constant(_, _) | Node.Lit(_) | Node.Free(_) => {
      throw IllegalStateException(s"a part without children mentions ${variable.local}: $node")
    }
  }

  /** A closure inside the value, its code kept and its captures made in the new frame. */
  private def reclosed(closure: Closure): Abstraction = {
    Abstraction(closure.captures.map(code), closure.abstraction.body)
  }
}
