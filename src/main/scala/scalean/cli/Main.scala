package scalean.cli

import java.util.concurrent.{ExecutionException, FutureTask}

import scalean.replay.{Parallelism, Replay, ReplayError}
import scalean.source.SourceError
import scalean.source.ndjson.NdjsonSource
import scalean.util.Result

/** The verdict on an input, its label on standard output and its exit code. */
enum Verdict(val label: String, val exitCode: Int) {
  case Accepted extends Verdict("accepted", 0)
  case Rejected extends Verdict("rejected", 1)
  case Declined extends Verdict("declined", 2)
  case InternalError extends Verdict("error", 3)
}

object Verdict {

  /**
   * A crashed check is an internal error; a failure declines when it reflects a configured bound or
   * an unsupported format; otherwise it rejects.
   */
  def of(failure: ReplayError | SourceError): Verdict = failure match {
    case ReplayError.Crashed(_, _) => InternalError
    case error: ReplayError => if error.isResourceLimit then Declined else Rejected
    case SourceError.UnsupportedFormat(_) => Declined
    case _: SourceError => Rejected
  }
}

object Main {
  def main(arguments: Array[String]): Unit = {
    val exitCode = CommandLine.parse(arguments.toSeq) match {
      case Result.Ok(Request.Check(options)) => {
        val verdict = Check(options).run()
        println(verdict.label)
        verdict.exitCode
      }
      case Result.Ok(Request.Usage(text)) => {
        print(text)
        CommandLine.usageTextExitCode
      }
      case Result.Err(error) => {
        Console.err.println(s"Error: ${error.message}")
        Console.err.println(CommandLine.usageHint)
        CommandLine.usageExitCode
      }
    }
    sys.exit(exitCode)
  }
}

/**
 * One check of an export. Reading the export and coordinating its replay run on a thread with the
 * configured stack size, as does each of the replay's checking threads.
 */
final class Check(options: Options) {
  def run(): Verdict = {
    val task = new FutureTask[Verdict](() => replay())
    val thread = new Thread(null, task, CommandLine.command, options.stackSize)
    thread.start()
    try task.get()
    catch {
      case failure: ExecutionException => {
        Console.err.println(Diagnostics.describe(failure.getCause))
        Verdict.InternalError
      }
    }
  }

  private def replay(): Verdict = {
    val source = options.input.fold(NdjsonSource.fromStream(System.in))(NdjsonSource.fromPath)
    Replay(options.config, Parallelism(options.jobs, options.stackSize)).run(source) match {
      case Result.Ok(summary) => {
        if options.verbose then Console.err.println(Diagnostics.describe(summary))
        Verdict.Accepted
      }
      case Result.Err(failure) => {
        Console.err.println(Diagnostics.describe(failure))
        Verdict.of(failure)
      }
    }
  }
}
