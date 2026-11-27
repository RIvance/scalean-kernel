package scalean.source.ndjson

import scalean.source.{InputProblem, SourceError}
import scalean.util.Result

/** The outcome of reading part of an export. */
private[ndjson] type Checked[T] = Result[T, SourceError]

/** A failure of reading an export. */
private[ndjson] def invalid[T](problem: NdjsonProblem): Checked[T] = Result.Err(SourceError.Invalid(problem))

/** Which table of an export a reference points into. */
enum TableKind(val noun: String) {
  case Name extends TableKind("name")
  case Level extends TableKind("level")
  case Expression extends TableKind("expression")
}

/** What is wrong with a record whose JSON is well formed. Record kinds and fields are named as in the format. */
enum RecordProblem {
  case MissingKind
  case SeveralKinds(kinds: List[String])
  case MissingIndex(kind: String)
  case UnexpectedIndex(kind: String)
  case OutOfRange(field: String, value: BigInt)
  case InvalidNumeral(text: String)

  def describe: String = this match {
    case MissingKind => "the record has no kind"
    case SeveralKinds(kinds) => s"the record has several kinds: ${kinds.mkString(", ")}"
    case MissingIndex(kind) => s"a '$kind' record lacks the index it defines"
    case UnexpectedIndex(kind) => s"a '$kind' record has an index it does not define"
    case OutOfRange(field, value) => s"'$field' is $value, which is out of range"
    case InvalidNumeral(text) => s"'$text' is not a decimal numeral"
  }
}

/** What is wrong with an export, located by the 1-based number of its line. */
enum NdjsonProblem extends InputProblem {
  case Malformed(line: Long, detail: String)
  case InvalidRecord(line: Long, problem: RecordProblem)
  case UndefinedReference(line: Long, table: TableKind, index: Long)
  case DuplicateDefinition(line: Long, table: TableKind, index: Long)
  case MissingMetadata
  case RepeatedMetadata(line: Long)

  def describe: String = this match {
    case Malformed(line, detail) => s"line $line: malformed JSON: $detail"
    case InvalidRecord(line, problem) => s"line $line: ${problem.describe}"
    case UndefinedReference(line, table, index) => s"line $line: ${table.noun} $index is used before it is defined"
    case DuplicateDefinition(line, table, index) => s"line $line: ${table.noun} $index is defined again"
    case MissingMetadata => "the export does not begin with its metadata"
    case RepeatedMetadata(line) => s"line $line: the metadata is given again"
  }
}
