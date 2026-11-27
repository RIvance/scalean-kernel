package scalean.source

import scalean.kernel.environment.ConstantInfo
import scalean.util.Result

/**
 * What a source of exported declarations yields, in dependency order: a header, then the exported
 * constants grouped into declarations. Inductive blocks carry the data the producing environment
 * derived (constructors, recursors); verifying it is not the source's responsibility.
 */
enum SourceDeclaration {
  case Header(formatVersion: String, producer: Option[String], leanVersion: Option[String])
  case Constant(constant: ConstantInfo)
  case InductiveBlock(
    types: Vector[ConstantInfo.Inductive],
    constructors: Vector[ConstantInfo.Constructor],
    recursors: Vector[ConstantInfo.Recursor]
  )
}

/**
 * A source of exported declarations. Every term it yields is fully resolved; it does not type check
 * and does not check that declarations follow their dependencies.
 */
trait DeclarationSource {

  /** Folds the declarations in order, stopping at the first failure of the source or of `step`. */
  def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[S, E | SourceError]
}

/** Which table of an export a reference points into. */
enum TableKind {
  case Name, Level, Expression
}

/** What is wrong with a record whose JSON is well formed. Record kinds are named as in the format. */
enum RecordProblem {
  case MissingKind
  case SeveralKinds(kinds: List[String])
  case MissingIndex(kind: String)
  case UnexpectedIndex(kind: String)
  case OutOfRange(field: String, value: BigInt)
  case InvalidNumeral(text: String)
}

/** Failures of reading an export, located by the 1-based number of the line. */
enum SourceError {
  case Unreadable(detail: String)
  case Malformed(line: Long, detail: String)
  case InvalidRecord(line: Long, problem: RecordProblem)
  case UndefinedReference(line: Long, table: TableKind, index: Long)
  case DuplicateDefinition(line: Long, table: TableKind, index: Long)
  case UnsupportedFormat(version: String)
}
