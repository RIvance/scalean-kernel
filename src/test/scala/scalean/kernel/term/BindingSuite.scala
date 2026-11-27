package scalean.kernel.term

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

/**
 * Substitution, abstraction, shifting and the derived properties of terms agree with their
 * textbook definitions on random terms. The generated terms share subterms across binder depths,
 * so the per-node memoization of the traversals is exercised where it matters.
 */
final class BindingSuite extends ScalaCheckSuite {
  private val supply = LocalSupply()
  private val locals: Vector[Local] =
    Vector("x", "y").map(name => supply.fresh(Name.of(name), Expr.prop, BinderInfo.Default))
  private val constants: Vector[Expr] = Vector("f", "a").map(name => Expr.Const(Name.of(name), Nil))

  // Definitions by structural recursion on the term as a tree

  private def mapChildren(term: Expr, depth: Int)(visit: (Expr, Int) => Expr): Expr = term match {
    case Expr.App(function, argument) => Expr.App(visit(function, depth), visit(argument, depth))
    case Expr.Lambda(name, domain, body, info) => Expr.Lambda(name, visit(domain, depth), visit(body, depth + 1), info)
    case Expr.Pi(name, domain, body, info) => Expr.Pi(name, visit(domain, depth), visit(body, depth + 1), info)
    case Expr.Let(name, tpe, value, body) => {
      Expr.Let(name, visit(tpe, depth), visit(value, depth), visit(body, depth + 1))
    }
    case Expr.Projection(structure, index, struct) => Expr.Projection(structure, index, visit(struct, depth))
    case leaf => leaf
  }

  private def lifted(term: Expr, start: Int, amount: Int, depth: Int = 0): Expr = term match {
    case Expr.BVar(index) if index >= start + depth => Expr.BVar(index + amount)
    case _ => mapChildren(term, depth)(lifted(_, start, amount, _))
  }

  private def lowered(term: Expr, start: Int, amount: Int, depth: Int = 0): Expr = term match {
    case Expr.BVar(index) if index >= start + depth => Expr.BVar(index - amount)
    case _ => mapChildren(term, depth)(lowered(_, start, amount, _))
  }

  /** Under `depth` binders, `#(depth + i)` becomes `values(i)`, itself shifted under the binders. */
  private def substituted(term: Expr, values: Vector[Expr], depth: Int = 0): Expr = term match {
    case Expr.BVar(index) if index >= depth => {
      val position = index - depth
      if position < values.size then lifted(values(position), 0, depth) else Expr.BVar(index - values.size)
    }
    case _ => mapChildren(term, depth)(substituted(_, values, _))
  }

  private def abstracted(term: Expr, over: Vector[Local], depth: Int = 0): Expr = term match {
    case Expr.FVar(local) if over.contains(local) => Expr.BVar(depth + over.size - 1 - over.indexOf(local))
    case _ => mapChildren(term, depth)(abstracted(_, over, _))
  }

  /** The children of a term with the number of binders each lies under, relative to the term. */
  private def childrenUnderBinders(term: Expr): List[(Expr, Int)] = term match {
    case Expr.Lambda(_, domain, body, _) => List(domain -> 0, body -> 1)
    case Expr.Pi(_, domain, body, _) => List(domain -> 0, body -> 1)
    case Expr.Let(_, tpe, value, body) => List(tpe -> 0, value -> 0, body -> 1)
    case _ => term.children.map(_ -> 0)
  }

  private def range(term: Expr): Int = term match {
    case Expr.BVar(index) => index + 1
    case _ => childrenUnderBinders(term).map((child, binders) => range(child) - binders).maxOption.getOrElse(0).max(0)
  }

  private def mentionsVariable(term: Expr, index: Int): Boolean = term match {
    case Expr.BVar(found) => found == index
    case _ => childrenUnderBinders(term).exists((child, binders) => mentionsVariable(child, index + binders))
  }

  private def mentionsLocal(term: Expr): Boolean = term match {
    case Expr.FVar(_) => true
    case _ => term.children.exists(mentionsLocal)
  }

  private def renamed(term: Expr): Expr = term match {
    case Expr.Lambda(_, domain, body, _) =>
      Expr.Lambda(Name.of("r"), renamed(domain), renamed(body), BinderInfo.Implicit)
    case Expr.Pi(_, domain, body, _) => Expr.Pi(Name.of("r"), renamed(domain), renamed(body), BinderInfo.Implicit)
    case _ => mapChildren(term, 0)((child, _) => renamed(child))
  }

  // Random terms

  private def terms(size: Int): Gen[Expr] = {
    val leaves = Gen.oneOf(
      Gen.choose(0, 3).map(Expr.BVar(_)),
      Gen.oneOf(locals).map(_.toExpr),
      Gen.oneOf(constants),
      Gen.const(Expr.prop),
      Gen.choose(0, 2).map(value => Expr.Lit(Literal.NatValue(Natural.fromLong(value).get)))
    )
    if size == 0 then leaves
    else {
      val smaller = terms(size / 2)
      Gen.frequency(
        2 -> leaves,
        3 -> Gen.zip(smaller, smaller).map(Expr.App(_, _)),
        2 ->
        Gen.zip(smaller, smaller).map((domain, body) => Expr.Lambda(Name.of("v"), domain, body, BinderInfo.Default)),
        1 -> Gen.zip(smaller, smaller).map((domain, body) => Expr.Pi(Name.of("v"), domain, body, BinderInfo.Default)),
        1 -> Gen.zip(smaller, smaller, smaller).map(Expr.Let(Name.of("v"), _, _, _)),
        1 -> smaller.map(Expr.Projection(Name.of("S"), 0, _)),
        // One node at several binder depths.
        2 -> smaller.map(shared =>
          Expr.App(shared, Expr.Lambda(Name.of("v"), shared, Expr.App(shared, shared), BinderInfo.Default))
        )
      )
    }
  }

  private val term: Gen[Expr] = Gen.sized(size => terms(size.min(24)))
  private val values: Gen[Vector[Expr]] =
    Gen.choose(0, 3).flatMap(count => Gen.listOfN(count, terms(4)).map(_.toVector))

  property("instantiation is substitution") {
    Prop.forAll(term, values) { (term, values) =>
      term.instantiate(values) == substituted(term, values) &&
      term.instantiateReversed(values) == substituted(term, values.reverse)
    }
  }

  property("lifting and lowering shift the variables above a start") {
    Prop.forAll(term, Gen.choose(0, 3), Gen.choose(0, 3)) { (term, start, amount) =>
      term.liftLooseBVars(start, amount) == lifted(term, start, amount) &&
      term.lowerLooseBVars(start + amount, amount) == lowered(term, start + amount, amount) &&
      term.liftLooseBVars(start, amount).lowerLooseBVars(start + amount, amount) == term
    }
  }

  property("abstraction replaces locals by variables, and instantiation undoes it on closed terms") {
    Prop.forAll(term) { term =>
      term.abstractOver(locals) == abstracted(term, locals) &&
      (term.hasLooseBVars || term.abstractOver(locals).instantiateReversed(locals.map(_.toExpr)) == term)
    }
  }

  property("derived properties agree with their definitions") {
    Prop.forAll(term, Gen.choose(0, 4)) { (term, index) =>
      term.looseBVarRange == range(term) &&
      term.hasFreeVariables == mentionsLocal(term) &&
      term.hasLooseBVar(index) == mentionsVariable(term, index)
    }
  }

  property("equality ignores binder names and information, and equal terms hash alike") {
    Prop.forAll(term, term) { (first, second) =>
      val copy = renamed(first)
      copy == first && copy.hashCode == first.hashCode && (first == second) == (renamed(first) == renamed(second))
    }
  }
}
