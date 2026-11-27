package scalean.replay

import scalean.kernel.contract.KernelError
import scalean.kernel.term.Name

/** What is wrong with the order or grouping of a source's declarations. */
enum StreamProblem {
  case MissingHeader
  case RepeatedHeader
  case OutsideBlock(constant: Name)
  case EmptyBlock
  case DuplicateConstant(constant: Name)
  case UnexportedConstructor(constructor: Name)
  case UnlistedConstructor(constructor: Name)
  case NotInOwnBlock(definition: Name)
  case IncompleteMutualBlock(missing: List[Name])
}

/** Why a replay stops. */
enum ReplayError {
  case Rejected(declaration: Name, error: KernelError)
  case DerivedMismatch(constant: Name, fields: List[String])
  case NotDerived(constant: Name)
  case NotExported(constant: Name)
  case NonCanonicalQuotient(constant: Name)
  case InvalidStream(problem: StreamProblem)

  /** Whether the replay stopped at a configured bound rather than at an invalid declaration. */
  def isResourceLimit: Boolean = this match {
    case Rejected(_, error) => error.isResourceLimit
    case _ => false
  }
}
