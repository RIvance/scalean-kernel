package scalean.cli

import java.util.concurrent.{ExecutionException, FutureTask}

import scalean.kernel.contract.KernelConfig
import scalean.replay.{Replay, ReplayError}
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

object Main {
  def main(arguments: Array[String]): Unit = {
    val exitCode = CommandLine.parse(arguments.toSeq) match {
      case Some(options) => {
        val verdict = Check(options).run()
        println(verdict.label)
        verdict.exitCode
      }
      case None => CommandLine.usageExitCode
    }
    sys.exit(exitCode)
  }
}

/** One check of an export, on a thread with the configured stack size. */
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
    Replay(KernelConfig(options.natLiteralByteLimit)).run(source) match {
      case Result.Ok(summary) => {
        if options.verbose then Console.err.println(Diagnostics.describe(summary))
        Verdict.Accepted
      }
      case Result.Err(error: ReplayError) => {
        Console.err.println(Diagnostics.describe(error))
        if error.isResourceLimit then Verdict.Declined else Verdict.Rejected
      }
      case Result.Err(error: SourceError) => {
        Console.err.println(Diagnostics.describe(error))
        error match {
          case SourceError.UnsupportedFormat(_) => Verdict.Declined
          case _ => Verdict.Rejected
        }
      }
    }
  }
}
