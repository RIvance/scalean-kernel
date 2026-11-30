package scalean.replay

import scala.annotation.tailrec
import scala.collection.immutable.{SortedMap, SortedSet}

import scalean.source.{Provenance, SourceError}
import scalean.util.Result

/**
 * The dependencies of replay nodes on nodes that are not yet verified: Kahn's algorithm, fed one
 * node at a time in position order. A node is ready once all its dependencies are verified. Edges
 * point to earlier positions, so the graph is acyclic by construction; mutual blocks are single
 * nodes. Each operation costs time proportional to the edges it adds or removes, so a replay costs
 * time linear in its nodes and edges.
 *
 * @param waiting for each node that is not ready, the number of its unverified dependencies
 * @param dependents for each unverified node, the nodes waiting for it
 * @param verified the verified nodes
 */
final private[replay] case class DependencyGraph(
  waiting: Map[Int, Int],
  dependents: Map[Int, List[Int]],
  verified: Set[Int]
) {

  /** The graph with the node at `position` added, and whether that node is ready. */
  def add(position: Int, dependencies: Set[Int]): (DependencyGraph, Boolean) = {
    val unverified = dependencies.filterNot(verified.contains)
    if unverified.isEmpty then {
      (this, true)
    } else {
      val waitedFor = unverified.foldLeft(dependents) { (map, dependency) =>
        map.updated(dependency, position :: map.getOrElse(dependency, Nil))
      }
      (DependencyGraph(waiting.updated(position, unverified.size), waitedFor, verified), false)
    }
  }

  /** The graph once the node at `position` is verified, and the nodes that became ready. */
  def verify(position: Int): (DependencyGraph, List[Int]) = {
    val (remaining, ready) = dependents.getOrElse(position, Nil).foldLeft((waiting, List.empty[Int])) {
      case ((counts, ready), dependent) => {
        val count = counts(dependent) - 1
        if count == 0 then (counts.removed(dependent), dependent :: ready)
        else (counts.updated(dependent, count), ready)
      }
    }
    (DependencyGraph(remaining, dependents.removed(position), verified + position), ready)
  }
}

private[replay] object DependencyGraph {
  val empty: DependencyGraph = DependencyGraph(Map.empty, Map.empty, Set.empty)
}

/** How a replay ends. */
private[replay] enum Conclusion {
  case Accepted(provenance: Provenance, declarations: Long)
  case Failed(error: ReplayError | SourceError)
}

/**
 * The scheduling of a replay's nodes, an immutable state that events advance. Each event yields the
 * next state and the nodes to start now. Nodes start lowest position first, once their dependencies
 * are verified, as long as fewer than `workers` run. The conclusion is that of a sequential replay:
 * the failure at the lowest position, once every node before it has been verified; otherwise
 * acceptance, once the source has ended and every node is verified. Nothing after a known failure
 * is started, since it cannot change the conclusion.
 *
 * Every outcome is a deterministic function of the node and the environment before it, with one
 * exception: memory, which every running check shares. A check that exhausts it while others run
 * is therefore not concluded: from then on nodes run one at a time, and it runs again alone.
 *
 * @param workers how many nodes may run at once
 * @param unfinished the nodes read and not yet concluded, by position
 * @param ready the nodes whose dependencies are verified, not yet started
 * @param running the started nodes, each with whether it runs alone
 * @param verified how many nodes are verified
 * @param nextPosition the position of the next node to read
 * @param failure the conclusion of the failure at the lowest position known, with that position
 * @param exclusive whether nodes run one at a time
 * @param provenance the provenance of a source that has ended without failure
 */
final private[replay] case class Schedule private (
  workers: Int,
  graph: DependencyGraph,
  unfinished: SortedMap[Int, ReplayNode],
  ready: SortedSet[Int],
  running: Map[Int, Boolean],
  verified: Long,
  nextPosition: Int,
  failure: Option[(Int, Conclusion)],
  exclusive: Boolean,
  provenance: Option[Provenance]
) {

  /** A node read from the source; nodes are read in position order. */
  def read(node: ReplayNode): (Schedule, Vector[ReplayNode]) = {
    require(node.position == nextPosition, s"node ${node.position} read at position $nextPosition")
    val advanced = copy(nextPosition = nextPosition + 1)
    node.task match {
      case ReplayTask.Reject(error) => advanced.failedAt(node.position, Conclusion.Failed(error)).started
      case _ => {
        val (added, isReady) = graph.add(node.position, node.dependencies)
        val queued = if isReady then ready + node.position else ready
        advanced.copy(graph = added, unfinished = unfinished.updated(node.position, node), ready = queued).started
      }
    }
  }

  /** The outcome of the check of the node at `position`. */
  def checked(position: Int, outcome: NodeOutcome): (Schedule, Vector[ReplayNode]) = {
    val alone = running(position)
    val stopped = copy(running = running.removed(position))
    outcome match {
      case NodeOutcome.Verified => {
        val (updated, nowReady) = graph.verify(position)
        stopped.copy(
          graph = updated,
          unfinished = unfinished.removed(position),
          ready = ready ++ nowReady,
          verified = verified + 1
        ).started
      }
      case _ if outcome.isMemoryExhaustion && !alone => stopped.copy(exclusive = true, ready = ready + position).started
      case NodeOutcome.Failed(error) => stopped.concludedAt(position, Conclusion.Failed(error))
      case NodeOutcome.Crashed(failure) => stopped.concludedAt(position, Conclusion.Failed(crash(position, failure)))
    }
  }

  /** The failure of a check that threw, under the name of the declaration it checked. */
  private def crash(position: Int, failure: Throwable): ReplayError = unfinished(position).task.admitted match {
    case Some(declaration) => ReplayError.Crashed(declaration.displayName, failure)
    case None => throw IllegalStateException(s"the node at $position rejects when read, but was checked")
  }

  /** The end of the source: its provenance, or the failure that ended it after the nodes read. */
  def ended(end: Result[Provenance, ReplayError | SourceError]): (Schedule, Vector[ReplayNode]) = end match {
    case Result.Ok(read) => copy(provenance = Some(read)).started
    case Result.Err(error) => failedAt(nextPosition, Conclusion.Failed(error)).started
  }

  /** Whether a failure is known: reading further cannot change the conclusion. */
  def isDecided: Boolean = failure.isDefined

  def isRunning: Boolean = running.nonEmpty

  /** The conclusion, once it is certain. */
  def conclusion: Option[Conclusion] = failure match {
    case Some((position, concluded)) => Option.when(isConcludedBefore(position))(concluded)
    case None => provenance.filter(_ => unfinished.isEmpty).map(read => Conclusion.Accepted(read, verified))
  }

  /** Whether every node before `position` is concluded. */
  private def isConcludedBefore(position: Int): Boolean = unfinished.headOption.forall((first, _) => first > position)

  /** The schedule once the node at `position` has failed. */
  private def concludedAt(position: Int, concluded: Conclusion): (Schedule, Vector[ReplayNode]) = {
    copy(unfinished = unfinished.removed(position)).failedAt(position, concluded).started
  }

  private def failedAt(position: Int, concluded: Conclusion): Schedule = {
    if failure.exists((first, _) => first < position) then this else copy(failure = Some(position -> concluded))
  }

  /** The schedule with every node started that may start now, and those nodes. */
  private def started: (Schedule, Vector[ReplayNode]) = {
    @tailrec
    def start(schedule: Schedule, starting: Vector[ReplayNode]): (Schedule, Vector[ReplayNode]) = {
      schedule.nextStart match {
        case Some(position) => {
          val alone = schedule.exclusive || schedule.workers == 1
          val next =
            schedule.copy(ready = schedule.ready - position, running = schedule.running.updated(position, alone))
          start(next, starting :+ schedule.unfinished(position))
        }
        case None => (schedule, starting)
      }
    }
    start(this, Vector.empty)
  }

  private def nextStart: Option[Int] = {
    val capacity = if exclusive then (if running.isEmpty then 1 else 0) else workers - running.size
    ready.headOption.filter(position => capacity > 0 && failure.forall((first, _) => position < first))
  }
}

private[replay] object Schedule {

  /** The schedule of a replay that has read nothing, for `workers` nodes at once. */
  def start(workers: Int): Schedule = {
    require(workers > 0, "a replay needs a worker")
    Schedule(workers, DependencyGraph.empty, SortedMap.empty, SortedSet.empty, Map.empty, 0, 0, None, false, None)
  }
}
