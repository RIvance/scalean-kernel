package scalean.kernel.semantic

import scalean.kernel.term.Expr
import scalean.util.{IdentityKey, Memo}

/**
 * Readback of values as terms. It is syntactic: a thunk is read back from its origin, its term with
 * the environment substituted, and never forced; a closure likewise, under its binder. Only the head
 * structure that evaluation computed is new, so `readback(whnf(evaluate(t)))` has the shape of the
 * current checker's `whnf(t)`: a reduced head over unreduced, instantiated arguments. Variables
 * become their locals.
 */
object Readback {
  def readback(value: Value): Expr = Reading().value(value)

  def readback(thunk: Thunk): Expr = Reading().thunk(thunk)

  /**
   * One readback. Its tables remember the term of each value and thunk read back, by identity:
   * values and thunks are immutable, so their terms never change, and a shared one is read back
   * once.
   */
  final private class Reading {
    private val values = Memo[IdentityKey[Value], Expr]()
    private val thunks = Memo[IdentityKey[Thunk], Expr]()

    def value(value: Value): Expr = values(IdentityKey(value)) {
      value match {
        case Value.Sort(level) => Expr.Sort(level)
        case Value.Lit(literal) => Expr.Lit(literal)
        case Value.Pi(name, domain, codomain, info) => Expr.Pi(name, thunk(domain), underBinder(codomain), info)
        case Value.Lambda(name, domain, body, info) => Expr.Lambda(name, thunk(domain), underBinder(body), info)
        case Value.Applied(head, arguments) => Expr.applications(this.head(head), arguments.map(thunk))
      }
    }

    def thunk(thunk: Thunk): Expr = thunks(IdentityKey(thunk)) {
      thunk.origin match {
        case Origin.Delayed(env, term) => substituted(term, env, binders = 0)
        case Origin.Ready(ready) => value(ready)
        case Origin.Defined(variable) => variable.local.toExpr
      }
    }

    private def head(head: Head): Expr = head match {
      case Head.Free(variable) => variable.local.toExpr
      case Head.Constant(name, levels) => Expr.Const(name, levels)
      case Head.Projection(structure, field, struct) => Expr.Projection(structure, field, thunk(struct))
    }

    private def underBinder(closure: Closure): Expr = closure match {
      case Closure.Body(env, term) => substituted(term, env, binders = 1)
    }

    /**
     * `term` under `binders` binders of its own, with its universe parameters instantiated and its
     * other bound variables replaced by the terms of their entries. Readbacks are closed terms, so
     * only the binders' own variables remain bound.
     */
    private def substituted(term: Expr, env: Env, binders: Int): Expr = {
      val instantiated = term.instantiateLevelParams(env.levels)
      val bound = (instantiated.looseBVarRange - binders).max(0)
      val entries = (0 until bound).map(index => thunk(env.entry(index).value))
      if entries.isEmpty then instantiated
      else instantiated.instantiate((0 until binders).map(Expr.BVar(_)) ++ entries)
    }
  }
}
