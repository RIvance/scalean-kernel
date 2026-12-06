package scalean.kernel.contract

import scalean.kernel.environment.{ConstantInfo, Environment}
import scalean.kernel.term.{Expr, Name}
import scalean.util.Duplicates

/** The checks that every admission shares, failing through the kernel scope. */
object Admissibility {

  /** The environment extended by constants whose names it does not declare (`check_name`, then `add_core`). */
  def declare(environment: Environment, constants: Iterable[ConstantInfo])(using scope: KernelScope): Environment = {
    constants.foldLeft(environment) { (extended, constant) =>
      ensureFresh(extended, constant.name)
      extended.add(constant)
    }
  }

  def ensureFresh(environment: Environment, name: Name)(using scope: KernelScope): Unit = {
    if environment.contains(name) then scope.fail(KernelError.AlreadyDeclared(name))
  }

  def ensureDistinct(levelParams: List[Name])(using scope: KernelScope): Unit = {
    Duplicates.first(levelParams).foreach(duplicate => scope.fail(KernelError.DuplicateLevelParameter(duplicate)))
  }

  /** Admitted terms are closed: a free variable has no meaning outside the declaration it came from. */
  def ensureClosed(constant: Name, term: Expr)(using scope: KernelScope): Unit = {
    if term.hasFreeVariables then scope.fail(KernelError.FreeVariables(constant))
  }

  /** Every bound variable of `term` is bound by one of its binders. */
  def ensureBound(term: Expr)(using scope: KernelScope): Unit = {
    if term.hasLooseBVars then scope.fail(KernelError.LooseBoundVariable(term))
  }
}
