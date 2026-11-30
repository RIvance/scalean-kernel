package scalean.cli

import scalean.replay.{ReplayError, ReplaySummary}
import scalean.source.SourceError

/** Human-readable diagnostics for standard error. */
object Diagnostics {
  def describe(summary: ReplaySummary): String = {
    val producer = List(summary.provenance.producer, summary.provenance.leanVersion).flatten.mkString(", ")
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
    case ReplayError.InvalidStream(problem) => s"invalid declaration stream: ${problem.describe}"
    case ReplayError.Crashed(declaration, failure) => s"$declaration: ${describe(failure)}"
  }

  def describe(error: SourceError): String = error match {
    case SourceError.Unreadable(detail) => s"unreadable input: $detail"
    case SourceError.UnsupportedFormat(version) => s"unsupported format version $version"
    case SourceError.Invalid(problem) => problem.describe
  }

  def describe(failure: ReplayError | SourceError): String = failure match {
    case error: ReplayError => describe(error)
    case error: SourceError => describe(error)
  }

  def describe(failure: Throwable): String = failure match {
    case _: StackOverflowError => "the checking thread exhausted its stack; see --stack-size"
    case _: OutOfMemoryError => "the checker exhausted its memory"
    case other => s"internal error: $other"
  }
}
