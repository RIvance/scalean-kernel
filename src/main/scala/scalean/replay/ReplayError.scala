package scalean.replay

import scalean.kernel.contract.KernelError
import scalean.kernel.term.Name

/** What is wrong with the order or grouping of a source's declarations. */
enum StreamProblem {
  case OutsideBlock(constant: Name)
  case EmptyBlock
  case DuplicateConstant(constant: Name)
  case UnexportedConstructor(constructor: Name)
  case NotInOwnBlock(definition: Name)
  case IncompleteMutualBlock(missing: List[Name])

  def describe: String = this match {
    case OutsideBlock(constant) => s"$constant is derived from an inductive declaration but given on its own"
    case EmptyBlock => "an inductive block declares no type"
    case DuplicateConstant(constant) => s"$constant is given twice"
    case UnexportedConstructor(constructor) => s"the constructor $constructor is listed but not given"
    case NotInOwnBlock(definition) => s"$definition is missing from the mutual block it lists"
    case IncompleteMutualBlock(missing) => s"a mutual block lacks ${missing.mkString(", ")}"
  }
}

/** Why a replay stops. */
enum ReplayError {
  case Rejected(declaration: Name, error: KernelError)
  case DerivedMismatch(constant: Name, fields: List[String])
  case NotDerived(constant: Name)
  case NotExported(constant: Name)
  case NonCanonicalQuotient(constant: Name)
  case InvalidStream(problem: StreamProblem)

  /** Checking the declaration threw: it exhausted the memory or its thread's stack, or broke an invariant. */
  case Crashed(declaration: Name, failure: Throwable)

  /** Whether the replay stopped at a configured bound rather than at an invalid declaration. */
  def isResourceLimit: Boolean = this match {
    case Rejected(_, error) => error.isResourceLimit
    case _ => false
  }
}
