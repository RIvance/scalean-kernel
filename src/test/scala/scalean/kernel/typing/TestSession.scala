package scalean.kernel.typing

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{DefinitionSafety, Environment}
import scalean.kernel.term.{LocalSupply, Name}
import scalean.util.Result

/** Sessions on values for tests, alone or beside a syntactic checker of the same declaration. */
object TestSession {

  /**
   * `operation` on a session for `environment`, within one kernel scope. The session opens binders
   * with locals of `locals`, which must be the supply of the locals the terms mention: locals are
   * unique only within one supply.
   */
  def run[T](
    environment: Environment,
    locals: LocalSupply = LocalSupply(),
    levelParams: List[Name] = Nil,
    config: KernelConfig = KernelConfig.default,
    safety: DefinitionSafety = DefinitionSafety.Safe
  )(operation: Session => T): Result[T, KernelError] = {
    KernelScope.run(operation(Session(environment, config, locals, safety, levelParams)))
  }

  /** `operation` on a session and a syntactic checker for the same declaration, within one kernel scope. */
  def beside[T](
    environment: Environment,
    locals: LocalSupply = LocalSupply(),
    levelParams: List[Name] = Nil,
    config: KernelConfig = KernelConfig.default
  )(operation: (Session, TypeChecker) => T): Result[T, KernelError] = {
    KernelScope.run {
      val session = Session(environment, config, locals, DefinitionSafety.Safe, levelParams)
      operation(session, TypeChecker(environment, config, locals, DefinitionSafety.Safe, levelParams))
    }
  }
}
