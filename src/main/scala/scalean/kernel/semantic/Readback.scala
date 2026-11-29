package scalean.kernel.semantic

import scalean.kernel.term.{Expr, Level}

/**
 * Readback of values as terms. It is syntactic: a thunk is read back from its origin, its term with
 * the environment substituted, and never forced; a closure likewise, under its binder. Only the head
 * structure that evaluation computed is new, so `readback(whnf(evaluate(t)))` has the shape of the
 * current checker's `whnf(t)`: a reduced head over unreduced, instantiated arguments. Variables
 * become their locals.
 *
 * The term of a value or thunk is a property of its immutable parts, so each keeps it in a lazy
 * field (`Value.term`, `Thunk.term`), and a shared one is read back once.
 */
object Readback {
  def readback(value: Value): Expr = value.term

  def readback(thunk: Thunk): Expr = thunk.term

  /** The term of a value, from the terms of its parts. */
  private[semantic] def termOf(value: Value): Expr = value match {
    case Value.Sort(level) => Expr.Sort(level)
    case Value.Lit(literal) => Expr.Lit(literal)
    case Value.Pi(name, domain, codomain, info) => Expr.Pi(name, domain.term, underBinder(codomain), info)
    case Value.Lambda(name, domain, body, info) => Expr.Lambda(name, domain.term, underBinder(body), info)
    case Value.Applied(head, arguments) => Expr.applications(termOf(head), arguments.map(_.term))
  }

  /** The term a thunk stands for, from its origin. */
  private[semantic] def termOf(origin: Origin): Expr = origin match {
    case Origin.Delayed(env, term) => substituted(term, env, binders = 0)
    case Origin.Ready(value) => value.term
    case Origin.Defined(variable) => variable.local.toExpr
  }

  private def termOf(head: Head): Expr = head match {
    case Head.Free(variable) => variable.local.toExpr
    case Head.Constant(name, levels) => Expr.Const(name, levels)
    case Head.Projection(structure, field, struct) => Expr.Projection(structure, field, struct.term)
  }

  private def underBinder(closure: Closure): Expr = closure match {
    case Closure.Body(env, term) => substituted(term, env, binders = 1)
  }

  /**
   * What stands in a substitution at a position the term does not mention, which is never read:
   * the entries of an environment that a term does not mention are not read back.
   */
  private val unmentioned: Expr = Expr.Sort(Level.Zero)

  /**
   * `term` under `binders` binders of its own, with its universe parameters instantiated and its
   * other bound variables replaced by the terms of their entries. Readbacks are closed terms, so
   * only the binders' own variables remain bound.
   */
  private def substituted(term: Expr, env: Env, binders: Int): Expr = {
    val instantiated = term.instantiateLevelParams(env.levels)
    val bound = (term.looseBVarRange - binders).max(0)
    val entries = (0 until bound).map { index =>
      if term.looseBVars.contains(binders + index) then env.entry(index).value.term else unmentioned
    }
    if entries.isEmpty then instantiated
    else instantiated.instantiate((0 until binders).map(Expr.BVar(_)) ++ entries)
  }
}
