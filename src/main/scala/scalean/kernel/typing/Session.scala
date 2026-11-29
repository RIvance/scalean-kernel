package scalean.kernel.typing

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{DefinitionSafety, Environment}
import scalean.kernel.semantic.{Evaluator, Readback, Value}
import scalean.kernel.term.{LocalSupply, Name}

/** How conversion treats literal arithmetic and `Bool.true` reflection on terms with free variables. */
enum ConversionMode {

  /** As the reference does by default: only on terms without free variables. */
  case Standard

  /** For the type of an `eagerReduce` argument: also on terms with free variables. */
  case Eager
}

/**
 * One checking session on values, over an environment snapshot: evaluation and weak head
 * normalization (`Evaluator`), inference on terms in environments (`Inference`) and the types of
 * values (`ValueTyping`), which call each other. Every variable it opens is a local of `locals`,
 * the supply of the declaration being checked. A session serves one declaration and is confined
 * to one thread.
 *
 * Definitional equality is the syntactic checker's, on the readbacks of the values compared.
 *
 * @param levelParams the universe parameters that checked terms may mention
 */
final class Session(
  private[typing] val environment: Environment,
  private[typing] val config: KernelConfig,
  locals: LocalSupply,
  private[typing] val safety: DefinitionSafety,
  private[typing] val levelParams: List[Name]
)(using scope: KernelScope) extends Evaluator(environment, config, locals), Inference, ValueTyping {

  /** The syntactic checker of the same declaration, which decides definitional equality. */
  private val syntactic = TypeChecker(environment, config, locals, safety, levelParams)

  private[typing] def fail(error: KernelError): Nothing = scope.fail(error)

  def isDefEq(left: Value, right: Value): Boolean = convertible(left, right, ConversionMode.Standard)

  /** Definitional equality of two well-typed values in `mode`. */
  def convertible(left: Value, right: Value, mode: ConversionMode): Boolean = {
    val (leftTerm, rightTerm) = (Readback.readback(left), Readback.readback(right))
    mode match {
      case ConversionMode.Standard => syntactic.isDefEq(leftTerm, rightTerm)
      case ConversionMode.Eager => syntactic.withEagerReduction(syntactic.isDefEq(leftTerm, rightTerm))
    }
  }
}
