package scalean.source

import scalean.kernel.environment.ConstantInfo
import scalean.util.Result

/**
 * What a source of exported declarations yields, in dependency order: the exported constants
 * grouped into declarations. Inductive blocks carry the data the producing environment derived
 * (constructors, recursors); verifying it is not the source's responsibility.
 */
enum SourceDeclaration {
  case Constant(constant: ConstantInfo)
  case InductiveBlock(
    types: Vector[ConstantInfo.Inductive],
    constructors: Vector[ConstantInfo.Constructor],
    recursors: Vector[ConstantInfo.Recursor]
  )
}

/** Who produced a source's declarations, as far as the source records it. */
final case class Provenance(producer: Option[String], leanVersion: Option[String])

/**
 * A source of exported declarations. Every term it yields is fully resolved; it does not type check
 * and does not check that declarations follow their dependencies.
 */
trait DeclarationSource {

  /**
   * Folds the declarations in order, stopping at the first failure of the source or of `step`; a
   * completed fold also yields the source's provenance.
   */
  def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[(Provenance, S), E | SourceError]
}

/** Something wrong with the content of a source, in that source's own terms. */
trait InputProblem {
  def describe: String
}

/** Why a source cannot yield its declarations. */
enum SourceError {
  case Unreadable(detail: String)
  case UnsupportedFormat(version: String)
  case Invalid(problem: InputProblem)
}
