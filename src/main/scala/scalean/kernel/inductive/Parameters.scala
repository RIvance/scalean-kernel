package scalean.kernel.inductive

import scala.annotation.tailrec

import scalean.kernel.term.{BinderKind, Expr, Local, LocalSupply}

/** The leading binders of a block's terms, which bind the block's parameters. */
private[inductive] object Parameters {

  /**
   * The first `count` binders of `term`, all of the given kind, opened with fresh locals that keep
   * their names, types and binder information (`get_params`), and the term under them; `None`
   * when the term has fewer such binders.
   */
  def open(term: Expr, count: Int, kind: BinderKind, locals: LocalSupply): Option[(Vector[Local], Expr)] = {
    @tailrec
    def openFrom(current: Expr, opened: Vector[Local]): Option[(Vector[Local], Expr)] = {
      if opened.size == count then {
        Some((opened, current))
      } else {
        (current, kind) match {
          case (Expr.Pi(name, domain, body, info), BinderKind.Pi) => {
            val parameter = locals.fresh(name, domain, info)
            openFrom(body.instantiateOne(parameter.toExpr), opened :+ parameter)
          }
          case (Expr.Lambda(name, domain, body, info), BinderKind.Lambda) => {
            val parameter = locals.fresh(name, domain, info)
            openFrom(body.instantiateOne(parameter.toExpr), opened :+ parameter)
          }
          case _ => None
        }
      }
    }
    openFrom(term, Vector.empty)
  }
}
