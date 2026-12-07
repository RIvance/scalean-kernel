package scalean.kernel

import java.lang.ref.WeakReference

/** Whether objects are still reachable, observed through weak references across full collections. */
object Reachability {

  /** How many collections a test waits for unreachable objects to be collected; one usually suffices. */
  private val collections = 10

  def collect(): Unit = System.gc()

  /** Whether every referent is collected within a few full collections. */
  def released(references: WeakReference[?]*): Boolean = {
    Iterator.continually(collect()).take(collections).exists(_ => references.forall(_.get eq null))
  }
}
