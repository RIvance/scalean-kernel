package scalean.kernel.term

import scalean.util.{IdentityKey, Memo}

/**
 * A closed term compiled for evaluation: code over the slots of a frame, in which sharing is
 * explicit.
 *
 * A frame is one activation of a piece of code. The root frame holds the program's leaves; the
 * frame of an abstraction holds its captures, then its argument. Each `Share` met on the way binds
 * the next slot. A subterm used more than once is bound once and read by slot, and a subterm that
 * does not mention a binder is bound outside it, in the frame of the innermost binder it mentions,
 * and captured by the abstractions in between: each abstraction holds exactly the thunks its body
 * reads. Slots are counted within one frame, so code means the same wherever it occurs.
 *
 * A program holds nothing of a checking session: it is a function of its term (`Program.of`), and
 * reading it back gives that term again.
 */
final class Program private[term] (val leaves: Vector[Leaf], val body: Code) {

  /** The term the program was compiled from, up to alpha-equivalence. */
  def term: Expr = Program.Reading().term(this)
}

object Program {

  /** The program of a closed term. */
  def of(term: Expr): Program = {
    require(!term.hasLooseBVars, "only a closed term is compiled")
    Compilation(term).program
  }

  /** What a slot holds while a program is read back: a leaf, the variable of a binder, or code in a frame. */
  private enum Entry {
    case Leaf(term: Expr)

    /** The variable of a binder that lies under `depth` binders. */
    case Variable(depth: Int)
    case Term(code: Code, frame: Vector[Entry])
  }

  /**
   * One reading of a program back into a term. A slot is read where it is used, at that place's
   * binder depth; its table remembers each slot's term at each depth, so that a slot used repeatedly
   * at one depth stays one shared node, and nothing is read at a depth where it is not used.
   */
  final private class Reading {
    private val terms = Memo[(IdentityKey[Entry], Int), Expr]()

    def term(program: Program): Expr = read(program.body, program.leaves.map(leaf => Entry.Leaf(leaf.term)), 0)

    private def read(code: Code, frame: Vector[Entry], depth: Int): Expr = code match {
      case Code.Slot(index) => at(frame(index), depth)
      case Code.Application(function, argument) => Expr.App(read(function, frame, depth), read(argument, frame, depth))
      case Code.Lambda(name, domain, body, info) => {
        Expr.Lambda(name, read(domain, frame, depth), inside(body, frame, depth), info)
      }
      case Code.Pi(name, domain, body, info) =>
        Expr.Pi(name, read(domain, frame, depth), inside(body, frame, depth), info)
      case Code.Let(name, tpe, value, body) => {
        Expr.Let(name, read(tpe, frame, depth), read(value, frame, depth), inside(body, frame, depth))
      }
      case Code.Projection(structure, field, struct) => Expr.Projection(structure, field, read(struct, frame, depth))
      case Code.Share(value, body) => read(body, frame :+ Entry.Term(value, frame), depth)
    }

    /** The body of an abstraction closed in `frame`, under one more binder. */
    private def inside(abstraction: Abstraction, frame: Vector[Entry], depth: Int): Expr = {
      val captured = abstraction.captures.map {
        case Code.Slot(index) => frame(index)
        case capture => Entry.Term(capture, frame)
      }
      read(abstraction.body, captured :+ Entry.Variable(depth), depth + 1)
    }

    private def at(entry: Entry, depth: Int): Expr = entry match {
      case Entry.Leaf(term) => term
      case Entry.Variable(binder) => Expr.BVar(depth - 1 - binder)
      case Entry.Term(code, frame) => terms((IdentityKey(entry), depth))(read(code, frame, depth))
    }
  }
}

/** A leaf of a program: what a root frame starts with, and the only place a universe level occurs. */
enum Leaf {
  case Sort(level: Level)
  case Constant(name: Name, levels: List[Level])
  case Lit(literal: Literal)
  case Free(local: Local)

  def term: Expr = this match {
    case Sort(level) => Expr.Sort(level)
    case Constant(name, levels) => Expr.Const(name, levels)
    case Lit(literal) => Expr.Lit(literal)
    case Free(local) => Expr.FVar(local)
  }
}

/**
 * Code over the slots of a frame. Its compound cases mirror those of `Expr`; a variable, a leaf, a
 * capture or a shared subterm is a `Slot`, and `Share` binds the next slot to its value for its body.
 */
enum Code {
  case Slot(index: Int)
  case Application(function: Code, argument: Code)
  case Lambda(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Pi(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Let(name: Name, tpe: Code, value: Code, body: Abstraction)
  case Projection(structure: Name, field: Int, struct: Code)
  case Share(value: Code, body: Code)
}

/**
 * The body of a binder over its own frame: the slots of its captures, then its argument, then the
 * shares its code binds. `captures` are codes in the frame where the binder is closed, one for each
 * capture slot: a slot there, or the code of a subterm this abstraction alone reads.
 */
final class Abstraction(val captures: Vector[Code], val body: Code)
