package scalean.replay

import scala.annotation.tailrec
import scala.util.Random

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

import scalean.kernel.environment.{ConstantInfo, ConstantVal, Declaration}
import scalean.kernel.term.{Expr, Name}
import scalean.source.{Provenance, SourceError}
import scalean.util.Result

/**
 * The schedule reaches the conclusion of a replay that checks its nodes one by one, whatever the
 * number of workers and the order in which checks finish. Replays are simulated: each node has a
 * fixed outcome, except that some exhaust memory when they do not run alone.
 */
final class ScheduleSuite extends ScalaCheckSuite {

  /** What checking a simulated node yields. */
  private enum Kind {
    case Valid, Invalid, Rejected, Crashing

    /** Exhausts the memory when other checks run at the same time, and is valid alone. */
    case Hungry
  }

  final private case class Simulated(dependencies: Set[Int], kind: Kind)

  private val provenance = Provenance(Some("simulation"), None)
  private val unreadable: SourceError = SourceError.Unreadable("simulated")
  private val crashes = Vector.tabulate(64)(position => IllegalStateException(s"simulated crash of $position"))

  private def errorAt(position: Int): ReplayError = ReplayError.NotExported(Name.of(s"node$position"))

  private def node(position: Int, simulated: Simulated): ReplayNode = {
    val task = simulated.kind match {
      case Kind.Rejected => ReplayTask.Reject(errorAt(position))
      case _ => ReplayTask.Admit(Declaration.QuotientDeclaration)
    }
    ReplayNode(position, task, simulated.dependencies)
  }

  private def outcome(position: Int, kind: Kind, alone: Boolean): NodeOutcome = kind match {
    case Kind.Valid => NodeOutcome.Verified
    case Kind.Invalid => NodeOutcome.Failed(errorAt(position))
    case Kind.Crashing => NodeOutcome.Crashed(crashes(position))
    case Kind.Hungry => if alone then NodeOutcome.Verified else NodeOutcome.Crashed(OutOfMemoryError())
    case Kind.Rejected => fail(s"the rejected node $position was started")
  }

  /** The conclusion of checking the nodes one by one, in position order. */
  private def sequential(nodes: Vector[Simulated], end: Result[Provenance, SourceError]): Conclusion = {
    val failure = nodes.zipWithIndex.iterator.map { (simulated, position) =>
      simulated.kind match {
        case Kind.Rejected => Some(Conclusion.Failed(errorAt(position)))
        case kind => {
          outcome(position, kind, alone = true) match {
            case NodeOutcome.Verified => None
            case NodeOutcome.Failed(error) => Some(Conclusion.Failed(error))
            case NodeOutcome.Crashed(crash) => {
              Some(Conclusion.Failed(ReplayError.Crashed(Declaration.QuotientDeclaration.displayName, crash)))
            }
          }
        }
      }
    }
    failure.collectFirst { case Some(conclusion) => conclusion }.getOrElse {
      end match {
        case Result.Ok(read) => Conclusion.Accepted(read, nodes.size.toLong)
        case Result.Err(error) => Conclusion.Failed(error)
      }
    }
  }

  /**
   * Runs a replay's schedule as `Replay` does: reading stops once the conclusion is decided, and a
   * finished check is chosen at random among the running ones. Every start is checked: its
   * dependencies are verified, it precedes every known failure, and no more than `workers` run.
   */
  private def simulate(
    nodes: Vector[Simulated],
    workers: Int,
    end: Result[Provenance, SourceError],
    random: Random
  ): Conclusion = {
    final case class State(
      schedule: Schedule,
      read: Int,
      ended: Boolean,
      running: Map[Int, Boolean],
      verified: Set[Int]
    )

    def started(state: State, step: (Schedule, Vector[ReplayNode])): State = {
      val (schedule, starting) = step
      val running = starting.foldLeft(state.running) { (running, started) =>
        assert(started.dependencies.subsetOf(state.verified), s"${started.position} started before its dependencies")
        assert(schedule.failure.forall((first, _) => started.position < first), s"${started.position} started late")
        running.updated(started.position, schedule.running(started.position))
      }
      assert(running.size <= workers, s"${running.size} checks run at once")
      state.copy(schedule = schedule, running = running)
    }

    @tailrec
    def run(state: State): Conclusion = state.schedule.conclusion match {
      case Some(conclusion) => conclusion
      case None => {
        val canRead = state.read < nodes.size && !state.schedule.isDecided
        val canEnd = state.read == nodes.size && !state.ended
        val finishing = state.running.keys.toVector.sorted
        val choices = finishing.size + (if canRead || canEnd then 1 else 0)
        assert(choices > 0, "the schedule waits for nothing and concludes nothing")
        val choice = random.nextInt(choices)
        if choice < finishing.size then {
          val position = finishing(choice)
          val alone = state.running(position)
          val result = outcome(position, nodes(position).kind, alone)
          val verified = if result == NodeOutcome.Verified then state.verified + position else state.verified
          val stopped = state.copy(running = state.running.removed(position), verified = verified)
          run(started(stopped, stopped.schedule.checked(position, result)))
        } else if canRead then {
          val next = state.copy(read = state.read + 1)
          run(started(next, state.schedule.read(node(state.read, nodes(state.read)))))
        } else {
          run(started(state.copy(ended = true), state.schedule.ended(end)))
        }
      }
    }

    run(State(Schedule.start(workers), 0, ended = false, Map.empty, Set.empty))
  }

  private val kinds: Gen[Kind] = Gen.frequency(
    70 -> Kind.Valid,
    8 -> Kind.Invalid,
    5 -> Kind.Rejected,
    3 -> Kind.Crashing,
    14 -> Kind.Hungry
  )

  private def simulatedNode(position: Int): Gen[Simulated] = for {
    dependencies <- Gen.listOf(Gen.choose(0, (position - 1).max(0))).map(_.toSet.filter(_ < position))
    kind <- kinds
  } yield Simulated(dependencies, kind)

  private val replays: Gen[(Vector[Simulated], Int, Result[Provenance, SourceError], Long)] = for {
    size <- Gen.choose(0, crashes.size)
    nodes <- Gen.sequence[Vector[Simulated], Simulated]((0 until size).map(simulatedNode))
    workers <- Gen.choose(1, 6)
    end <- Gen.frequency(9 -> Result.Ok(provenance), 1 -> Result.Err(unreadable))
    seed <- Gen.long
  } yield (nodes, workers, end, seed)

  property("the conclusion is that of checking the nodes one by one, whatever the order of completion") {
    Prop.forAll(replays) { (nodes, workers, end, seed) =>
      val expected = sequential(nodes, end)
      (0 until 8).forall { attempt =>
        val concluded = simulate(nodes, workers, end, Random(seed + attempt))
        assertEquals(concluded, expected, clue((workers, nodes)))
        true
      }
    }
  }

  test("a node starts once its dependencies are verified") {
    val (afterFirst, startedFirst) = Schedule.start(2).read(node(0, Simulated(Set.empty, Kind.Valid)))
    val (afterSecond, startedSecond) = afterFirst.read(node(1, Simulated(Set(0), Kind.Valid)))
    assertEquals((startedFirst.map(_.position), startedSecond.map(_.position)), (Vector(0), Vector.empty))
    assertEquals(afterSecond.checked(0, NodeOutcome.Verified)._2.map(_.position), Vector(1))
  }

  test("nothing after a known failure starts, and the failure concludes once the nodes before it are verified") {
    val (reading, _) = Schedule.start(4).read(node(0, Simulated(Set.empty, Kind.Valid)))
    val (failed, _) = reading.read(node(1, Simulated(Set.empty, Kind.Rejected)))
    val (later, starting) = failed.read(node(2, Simulated(Set.empty, Kind.Valid)))
    assert(later.isDecided)
    assertEquals(starting, Vector.empty)
    assertEquals(later.conclusion, None)
    assertEquals(later.checked(0, NodeOutcome.Verified)._1.conclusion, Some(Conclusion.Failed(errorAt(1))))
  }

  test("a check that exhausts memory while others run runs again alone") {
    val (both, _) = (0 until 2).foldLeft((Schedule.start(2), Vector.empty[ReplayNode])) { case ((schedule, _), p) =>
      schedule.read(node(p, Simulated(Set.empty, Kind.Valid)))
    }
    val (retrying, again) = both.checked(0, NodeOutcome.Crashed(OutOfMemoryError()))
    assertEquals(again, Vector.empty)
    val (_, alone) = retrying.checked(1, NodeOutcome.Verified)
    assertEquals(alone.map(_.position), Vector(0))
  }

  test("a check that exhausts memory alone fails under the name of its declaration") {
    val axiom = Declaration.AxiomDeclaration(ConstantInfo.Axiom(ConstantVal(Name.of("Huge"), Nil, Expr.prop), false))
    val (running, _) = Schedule.start(1).read(ReplayNode(0, ReplayTask.Admit(axiom), Set.empty))
    val exhausted = OutOfMemoryError()
    val (concluded, _) = running.checked(0, NodeOutcome.Crashed(exhausted))
    assertEquals(concluded.conclusion, Some(Conclusion.Failed(ReplayError.Crashed(Name.of("Huge"), exhausted))))
  }
}
