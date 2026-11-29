package scalean.kernel.typing

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{DefinitionSafety, Environment}
import scalean.kernel.semantic.Evaluator
import scalean.kernel.term.{LocalSupply, Name}

/**
 * One checking session on values, over an environment snapshot: evaluation and weak head
 * normalization (`Evaluator`), inference on terms in environments (`Inference`), the types of
 * values (`ValueTyping`) and definitional equality of values (`ValueConversion`), which call each
 * other. Every variable it opens is a local of `locals`, the supply of the declaration being
 * checked. A session serves one declaration and is confined to one thread; its tables are dropped
 * with it.
 *
 * @param levelParams the universe parameters that checked terms may mention
 */
final class Session(
  private[typing] val environment: Environment,
  private[typing] val config: KernelConfig,
  locals: LocalSupply,
  private[typing] val safety: DefinitionSafety,
  private[typing] val levelParams: List[Name]
)(using scope: KernelScope) extends Evaluator(environment, config, locals), Inference, ValueTyping, ValueConversion {

  private[typing] def fail(error: KernelError): Nothing = scope.fail(error)
}
