package scalean.source.ndjson

import java.io.{BufferedReader, IOException, InputStream, InputStreamReader, UncheckedIOException}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*
import scala.util.{Failure, Success, Using}

import com.github.plokhotnyuk.jsoniter_scala.core.{JsonReaderException, ReaderConfig, readFromString}

import scalean.source.{DeclarationSource, Provenance, SourceDeclaration, SourceError}
import scalean.util.Result

/**
 * An export in lean4export's NDJSON format as a declaration source. Each line is one JSON value,
 * decoded by jsoniter-scala's derived codecs, validated, and resolved against the tables of the
 * lines before it. The first record is the export's metadata, with a supported format version. A
 * fold reads the input once, line by line.
 */
final class NdjsonSource private (open: () => BufferedReader) extends DeclarationSource {
  def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[(Provenance, S), E | SourceError] = {
    val folded = Using(open()) { reader =>
      val numbered = reader.lines().iterator().asScala.zip(Iterator.iterate(1L)(_ + 1))
      val records = numbered.filterNot((text, _) => text.isBlank)
      Result
        .foldLeft(records, Reading(ExportTables.initial, None, initial)) { case (reading, (text, line)) =>
          NdjsonSource.record(text, line).flatMap(reading.read(_, line, step))
        }
        .flatMap(_.finished)
    }
    folded match {
      case Success(result) => result
      case Failure(error: IOException) => Result.Err(SourceError.Unreadable(error.getMessage))
      case Failure(error: UncheckedIOException) => Result.Err(SourceError.Unreadable(error.getCause.getMessage))
      case Failure(error) => throw error
    }
  }

  /** A fold after some lines: the tables, the provenance once the metadata is read, and the caller's state. */
  final private case class Reading[S](tables: ExportTables, provenance: Option[Provenance], state: S) {
    def read[E](
      record: ExportRecord,
      line: Long,
      step: (S, SourceDeclaration) => Result[S, E]
    ): Result[Reading[S], E | SourceError] = (record, provenance) match {
      case (ExportRecord.Metadata(version, producer, leanVersion), None) => {
        if version == NdjsonSource.formatVersion then
          Result.Ok(copy(provenance = Some(Provenance(producer, leanVersion))))
        else Result.Err(SourceError.UnsupportedFormat(version))
      }
      case (ExportRecord.Metadata(_, _, _), Some(_)) => invalid(NdjsonProblem.RepeatedMetadata(line))
      case (_, None) => invalid(NdjsonProblem.MissingMetadata)
      case (ExportRecord.Entry(entry), Some(_)) => tables.define(entry, line).map(defined => copy(tables = defined))
      case (ExportRecord.Declaration(declaration), Some(_)) => {
        tables.resolve(declaration, line).flatMap(resolved => step(state, resolved)).map(next => copy(state = next))
      }
    }

    def finished: Result[(Provenance, S), SourceError] = provenance match {
      case Some(read) => Result.Ok((read, state))
      case None => invalid(NdjsonProblem.MissingMetadata)
    }
  }
}

object NdjsonSource {

  /** The version of the lean4export format specification this source implements. */
  val formatVersion: String = "3.1.0"

  /**
   * The format does not bound the length of string literals, so strings may use the largest
   * character buffer jsoniter-scala accepts. Parse errors name the offending position without a
   * dump of the input.
   */
  private val readerConfig: ReaderConfig = ReaderConfig
    .withMaxCharBufSize(Int.MaxValue - 2)
    .withAppendHexDumpToParseException(false)

  def fromPath(path: Path): NdjsonSource = new NdjsonSource(() => Files.newBufferedReader(path, StandardCharsets.UTF_8))

  /** A source over a stream, which can be folded once. */
  def fromStream(stream: InputStream): NdjsonSource = {
    new NdjsonSource(() => new BufferedReader(new InputStreamReader(stream, StandardCharsets.UTF_8)))
  }

  private def record(text: String, line: Long): Checked[ExportRecord] = {
    val decoded: Checked[ExportLine] = {
      try Result.Ok(readFromString[ExportLine](text, readerConfig))
      catch case error: JsonReaderException => invalid(NdjsonProblem.Malformed(line, error.getMessage))
    }
    decoded.flatMap(RecordValidation(line).validate)
  }
}
