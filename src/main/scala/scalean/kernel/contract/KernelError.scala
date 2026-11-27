package scalean.kernel.contract

import scalean.kernel.term.{Expr, Name}

/** Why a projection is ill formed. */
enum ProjectionError {
  case NotAStructure(tpe: Expr)
  case StructureMismatch(expected: Name, actual: Name)
  case FieldIndexOutOfRange(fieldIndex: Int)
  case DataFromProposition(fieldIndex: Int)
  case IllFormedConstructor(constructor: Name)
}

/** Why a block of mutual definitions is ill formed. */
enum MutualDefinitionError {
  case EmptyBlock
  case SafeDefinitions
  case MixedSafety
  case MixedLevelParameters
  case DuplicateName(name: Name)
}

/** Why an inductive declaration is rejected. */
enum InductiveError {
  case EmptyBlock
  case InvalidParameterCount(count: Int)
  case ReservedNestedPrefix(constant: Name)
  case NonUniformOccurrence(constructor: Name, inductive: Name)
  case ParameterCountMismatch(constant: Name)
  case ParameterMismatch(inductive: Name)
  case UniverseMismatch(inductive: Name)
  case ConstructorParameterMismatch(constructor: Name, argument: Int)
  case FieldUniverseTooLarge(constructor: Name, argument: Int)
  case NonPositiveOccurrence(constructor: Name, argument: Int)
  case InvalidOccurrence(constructor: Name, argument: Int)
  case InvalidReturnType(constructor: Name)
  case NestedParameterWithLooseVariables(inductive: Name)
  case IllFormedNestedOccurrence(inductive: Name)
  case RecursorNotTypePreserving(constructor: Name)
}

/** Why the quotient package cannot be declared. */
enum QuotientError {
  case MissingEq
  case UnexpectedEq
  case UnexpectedEqRefl
}

/** A configured bound that a kernel operation reached. */
enum ResourceLimit {
  case NatLiteralSize(bytes: Long, limit: Long)
}

/** Structured failures of kernel operations. */
enum KernelError {
  case UnknownConstant(name: Name)
  case AlreadyDeclared(name: Name)
  case DuplicateLevelParameter(parameter: Name)
  case UndeclaredLevelParameter(parameter: Name)
  case LevelArityMismatch(constant: Name, expected: Int, actual: Int)
  case FreeVariables(constant: Name)
  case UnsafeReference(constant: Name)
  case PartialReference(constant: Name)
  case LooseBoundVariable(term: Expr)
  case SortExpected(term: Expr)
  case FunctionExpected(term: Expr)
  case ArgumentTypeMismatch(application: Expr, expected: Expr, actual: Expr)
  case LetTypeMismatch(name: Name, expected: Expr, actual: Expr)
  case InvalidProjection(projection: Expr, reason: ProjectionError)
  case DeclarationTypeMismatch(name: Name, expected: Expr, actual: Expr)
  case TheoremNotProposition(name: Name)
  case InvalidMutualDefinitions(reason: MutualDefinitionError)
  case InvalidInductive(reason: InductiveError)
  case InvalidQuotientPrerequisite(reason: QuotientError)
  case ResourceLimitExceeded(limit: ResourceLimit)

  /** Whether the failure reflects a configured bound rather than an invalid declaration. */
  def isResourceLimit: Boolean = this match {
    case ResourceLimitExceeded(_) => true
    case _ => false
  }
}
