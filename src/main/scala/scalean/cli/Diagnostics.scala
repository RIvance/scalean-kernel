package scalean.cli

import scalean.replay.{ReplayError, ReplaySummary}
import scalean.source.SourceError

/** Human-readable diagnostics for standard error. */
object Diagnostics {
  def describe(summary: ReplaySummary): String = {
    val producer = List(summary.header.producer, summary.header.leanVersion).flatten.mkString(", ")
    val origin = if producer.isEmpty then "" else s" ($producer)"
    s"checked ${summary.declarations} declarations, ${summary.constants} constants$origin"
  }

  def describe(error: ReplayError): String = error match {
    case ReplayError.Rejected(declaration, reason) => s"$declaration: $reason"
    case ReplayError.DerivedMismatch(constant, fields) => {
      s"$constant: the exported constant differs from the derived one in ${fields.mkString(", ")}"
    }
    case ReplayError.NotDerived(constant) => s"$constant: exported, but the kernel derives no such constant"
    case ReplayError.NotExported(constant) => s"$constant: derived by the kernel, but missing from the export"
    case ReplayError.NonCanonicalQuotient(constant) => s"$constant: not the kernel's quotient constant"
    case ReplayError.InvalidStream(problem) => s"invalid declaration stream: $problem"
  }

  def describe(error: SourceError): String = error match {
    case SourceError.Unreadable(detail) => s"unreadable input: $detail"
    case SourceError.Malformed(line, detail) => s"line $line: malformed JSON: $detail"
    case SourceError.InvalidRecord(line, problem) => s"line $line: invalid record: $problem"
    case SourceError.UndefinedReference(line, table, index) =>
      s"line $line: undefined ${table.toString.toLowerCase} $index"
    case SourceError.DuplicateDefinition(line, table, index) =>
      s"line $line: ${table.toString.toLowerCase} $index defined twice"
    case SourceError.UnsupportedFormat(version) => s"unsupported format version $version"
  }

  def describe(failure: Throwable): String = failure match {
    case _: StackOverflowError => "the checking thread exhausted its stack; see --stack-size"
    case _: OutOfMemoryError => "the checker exhausted its memory"
    case other => s"internal error: $other"
  }
}
