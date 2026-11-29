package scalean.replay

import java.util.concurrent.{ExecutorService, Executors, LinkedBlockingQueue, ThreadFactory}
import java.util.concurrent.atomic.AtomicInteger

import scalean.util.Result

/**
 * How many declarations a replay checks at once, and the stack size of each check's thread, in
 * bytes. Checking recurses as deep as terms are nested.
 */
final case class Parallelism(jobs: Int, stackSize: Long) {
  require(jobs > 0, "a replay needs at least one job")
  require(stackSize > 0, "a stack size is positive")
}

/**
 * The threads that check the nodes of one replay. A check receives only immutable values (its task
 * and the environment before it) and hands its outcome back through one queue, the only state that
 * the threads share. Workers belong to one replay run and are closed with it.
 */
final private class Workers(parallelism: Parallelism) extends AutoCloseable {
  private val outcomes = LinkedBlockingQueue[(Int, NodeOutcome)]()

  private val threads: ThreadFactory = {
    val created = AtomicInteger()
    runnable => {
      val thread = new Thread(null, runnable, s"replay-worker-${created.incrementAndGet()}", parallelism.stackSize)
      thread.setDaemon(true)
      thread
    }
  }

  private val pool: ExecutorService = Executors.newFixedThreadPool(parallelism.jobs, threads)

  /** Runs `check` for the node at `position`; its outcome arrives through `poll` or `await`. */
  def start(position: Int, check: () => Result[Unit, ReplayError]): Unit = {
    pool.execute { () =>
      val outcome = {
        try NodeOutcome.of(check())
        catch case failure: Throwable => NodeOutcome.Crashed(failure)
      }
      outcomes.put(position -> outcome)
    }
  }

  /** An outcome that has arrived, if any. */
  def poll(): Option[(Int, NodeOutcome)] = Option(outcomes.poll())

  /** The next outcome, waiting for it. */
  def await(): (Int, NodeOutcome) = outcomes.take()

  /** Stops the threads; a check still running finishes unheard. */
  def close(): Unit = pool.shutdownNow(): Unit
}
