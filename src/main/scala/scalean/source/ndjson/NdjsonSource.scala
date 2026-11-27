package scalean.source.ndjson

import java.io.{BufferedReader, IOException, InputStreamReader}
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*
import scala.util.{Failure, Success, Using}

import com.github.plokhotnyuk.jsoniter_scala.core.{JsonReaderException, ReaderConfig, readFromString}

import scalean.source.{DeclarationSource, SourceDeclaration, SourceError}
import scalean.util.Result

/**
 * An export in lean4export's NDJSON format as a declaration source. Each line is one JSON value,
 * decoded by jsoniter-scala's derived codecs, validated, and resolved against the tables of the
 * lines before it. A fold reads the input once, line by line.
 */
final class NdjsonSource private (open: () => BufferedReader) extends DeclarationSource {
  def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[S, E | SourceError] = {
    val folded = Using(open()) { reader =>
      val lines = reader.lines().iterator().asScala.zipWithIndex.map((text, index) => (text, index.toLong + 1))
      val records = lines.filterNot((text, _) => text.isBlank)
      Result.foldLeft(records, (ExportTables.initial, initial)) { case ((tables, state), (text, line)) =>
        NdjsonSource.record(text, line).flatMap(tables.absorb(_, line)).flatMap {
          case (extended, None) => Result.Ok((extended, state))
          case (extended, Some(declaration)) => step(state, declaration).map(next => (extended, next))
        }
      }
    }
    folded match {
      case Success(result) => result.map(_._2)
      case Failure(error: IOException) => Result.Err(SourceError.Unreadable(error.getMessage))
      case Failure(error: java.io.UncheckedIOException) => Result.Err(SourceError.Unreadable(error.getCause.getMessage))
      case Failure(error) => throw error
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
  def fromStream(stream: java.io.InputStream): NdjsonSource = {
    new NdjsonSource(() => new BufferedReader(new InputStreamReader(stream, StandardCharsets.UTF_8)))
  }

  private def record(text: String, line: Long): Result[ExportRecord, SourceError] = {
    val decoded =
      try Result.Ok(readFromString[ExportLine](text, readerConfig))
      catch case error: JsonReaderException => Result.Err(SourceError.Malformed(line, error.getMessage))
    decoded.flatMap(RecordValidation(line).validate)
  }
}
