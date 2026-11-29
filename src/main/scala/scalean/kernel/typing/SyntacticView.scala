package scalean.kernel.typing

import scalean.kernel.semantic.Env
import scalean.kernel.term.Expr

/**
 * A session's judgements on closed terms, for the checks whose inputs and outputs are syntax: the
 * inductive module walks telescopes and compares what it derives with the export. Types and weak
 * head normal forms are read back (`Readback`), so they have the shapes the reference's terms have:
 * a reduced head over unreduced, instantiated arguments. Terms may mention the declaration's locals.
 */
final class SyntacticView(session: Session) {

  /** The type of `term`, verifying that it is well typed. */
  def check(term: Expr): Expr = session.check(term, Env.empty).term

  /** The type of `term`, which is known to be well typed. */
  def infer(term: Expr): Expr = session.inferType(term, Env.empty).term

  def whnf(term: Expr): Expr = value(term).whnf.term

  def isDefEq(left: Expr, right: Expr): Boolean = session.isDefEq(value(left), value(right))

  /** The term, or else its weak head normal form, as a sort; `SortExpected` otherwise. */
  def ensureSort(term: Expr): Expr.Sort = Expr.Sort(session.ensureSort(value(term)).level)

  /** The sort of a term that is a type. */
  def sortOf(tpe: Expr): Expr.Sort = Expr.Sort(session.sortOf(value(tpe)).level)

  /** Whether a type is a proposition: its sort is always `Prop`. */
  def isProposition(tpe: Expr): Boolean = session.isProposition(value(tpe))

  private def value(term: Expr) = session.evaluate(term, Env.empty)
}
