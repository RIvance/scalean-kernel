package scalean.replay

import scala.annotation.tailrec

import scalean.kernel.contract.KernelConfig
import scalean.source.{DeclarationSource, Provenance, SourceDeclaration, SourceError}
import scalean.util.Result

/** What a successful replay established. */
final case class ReplaySummary(provenance: Provenance, declarations: Long, constants: Int)

/**
 * Replays a source: admits its declarations and verifies every constant the kernel derives
 * against the exported one. Exported data that the kernel can derive is never trusted.
 *
 * Declarations are checked as soon as the declarations they depend on are verified, up to
 * `parallelism.jobs` at once, each in the environment of the declarations before it. The result,
 * failure or summary, is the one a replay checking the declarations one by one would give.
 */
final class Replay(config: KernelConfig, parallelism: Parallelism) {

  def run(source: DeclarationSource): Result[ReplaySummary, ReplayError | SourceError] = {
    val workers = Workers(parallelism)
    try Run(workers).replay(source)
    finally workers.close()
  }

  /** Reading stops once the conclusion no longer depends on the declarations still unread. */
  private case object Decided

  /**
   * One replay, coordinated on the calling thread: it reads the source, advances the schedule, and
   * starts the checks the schedule asks for. Its state is the reader's and the schedule's, after
   * the last declaration read or outcome received.
   */
  final private class Run(workers: Workers) {
    private var reader: ReplayReader = ReplayReader.initial
    private var schedule: Schedule = Schedule.start(parallelism.jobs)

    def replay(source: DeclarationSource): Result[ReplaySummary, ReplayError | SourceError] = {
      source.fold(())((_, declaration) => read(declaration)) match {
        case Result.Ok((provenance, ())) => {
          reader.finish.foreach(node => advance(schedule.read(node)))
          advance(schedule.ended(Result.Ok(provenance)))
        }
        case Result.Err(Decided) => ()
        case Result.Err(error: SourceError) => advance(schedule.ended(Result.Err(error)))
      }
      val conclusion = concluded()
      while schedule.isRunning do receive(workers.await())
      conclusion match {
        case Conclusion.Accepted(provenance, declarations) => {
          Result.Ok(ReplaySummary(provenance, declarations, reader.history.constantCount))
        }
        case Conclusion.Failed(error) => Result.Err(error)
        case Conclusion.Crashed(failure) => throw failure
      }
    }

    private def read(declaration: SourceDeclaration): Result[Unit, Decided.type] = {
      val (next, completed) = reader.read(declaration)
      reader = next
      completed.foreach(node => advance(schedule.read(node)))
      Iterator.continually(workers.poll()).takeWhile(_.isDefined).flatten.foreach(receive)
      if schedule.isDecided then Result.Err(Decided) else Result.Ok(())
    }

    private def receive(outcome: (Int, NodeOutcome)): Unit = advance(schedule.checked(outcome._1, outcome._2))

    private def advance(step: (Schedule, Vector[ReplayNode])): Unit = {
      val (next, starting) = step
      schedule = next
      starting.foreach { node =>
        val environment = reader.history.before(node.position)
        workers.start(node.position, () => node.task.check(environment, config))
      }
    }

    /** Waits for outcomes until the conclusion is certain; some check runs until then. */
    @tailrec
    private def concluded(): Conclusion = schedule.conclusion match {
      case Some(conclusion) => conclusion
      case None if !schedule.isRunning => throw IllegalStateException("no check runs, and nothing is concluded")
      case None => {
        receive(workers.await())
        concluded()
      }
    }
  }
}
