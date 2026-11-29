package scalean.kernel.semantic

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{DefinitionSafety, Environment}
import scalean.kernel.term.{LocalSupply, Name}
import scalean.kernel.typing.TypeChecker
import scalean.util.Result

/**
 * An evaluator whose judgements are those of the syntactic checker, on read-back terms, so that
 * evaluation can be compared with the checker's own reductions.
 */
final class CheckedEvaluator(environment: Environment, val checker: TypeChecker, config: KernelConfig)(
  using scope: KernelScope
) extends Evaluator(environment, config) {
  def typeOf(value: Thunk): Value = evaluate(checker.infer(Readback.readback(value)), Env.empty)

  def isDefEq(left: Value, right: Value): Boolean = {
    checker.isDefEq(Readback.readback(left), Readback.readback(right))
  }
}

object CheckedEvaluator {

  /**
   * `operation` on an evaluator and a checker for `environment`, within one kernel scope. The
   * checker opens binders with locals of `locals`, which must be the supply of the locals the
   * evaluated terms mention: locals are unique only within one supply.
   */
  def run[T](
    environment: Environment,
    locals: LocalSupply = LocalSupply(),
    levelParams: List[Name] = Nil,
    config: KernelConfig = KernelConfig.default
  )(operation: CheckedEvaluator => T): Result[T, KernelError] = {
    KernelScope.run {
      val checker = TypeChecker(environment, config, locals, DefinitionSafety.Safe, levelParams)
      operation(CheckedEvaluator(environment, checker, config))
    }
  }
}
