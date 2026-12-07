package scalean.kernel.term

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

/**
 * Compiled programs read back to their terms, and their code keeps the invariants of compilation
 * on random terms that share subterms within and across binder depths: every slot is bound where
 * it is read, a binder captures exactly what its body reads, nothing is compiled under a binder it
 * does not mention, and one frame writes each meaning once.
 */
final class ProgramSuite extends ScalaCheckSuite {
  private val supply = LocalSupply()
  private val local = supply.fresh(Name.of("x"), Expr.prop, BinderInfo.Default)
  private val f = Expr.Const(Name.of("f"), Nil)
  private val g = Expr.Const(Name.of("g"), Nil)
  private val a = Expr.Const(Name.of("a"), Nil)
  private val constants = Vector(f, g, a)

  private def lambda(body: Expr): Expr = Expr.Lambda(Name.of("v"), Expr.prop, body, BinderInfo.Default)

  private def apply(function: Expr, arguments: Expr*): Expr = Expr.applications(function, arguments)

  // Random terms

  private def terms(size: Int): Gen[Expr] = {
    val leaves = Gen.oneOf(
      Gen.choose(0, 3).map(Expr.BVar(_)),
      Gen.const(local.toExpr),
      Gen.oneOf(constants),
      Gen.const(Expr.prop),
      Gen.choose(0, 2).map(value => Expr.Lit(Literal.NatValue(Natural.fromLong(value).get)))
    )
    if size == 0 then leaves
    else {
      val smaller = terms(size / 2)
      Gen.frequency(
        2 -> leaves,
        3 -> Gen.zip(smaller, smaller).map(Expr.App(_, _)),
        2 ->
        Gen.zip(smaller, smaller).map((domain, body) => Expr.Lambda(Name.of("v"), domain, body, BinderInfo.Default)),
        1 -> Gen.zip(smaller, smaller).map((domain, body) => Expr.Pi(Name.of("w"), domain, body, BinderInfo.Implicit)),
        1 -> Gen.zip(smaller, smaller, smaller).map(Expr.Let(Name.of("l"), _, _, _)),
        1 -> smaller.map(Expr.Projection(Name.of("S"), 0, _)),
        // One node at several binder depths.
        2 -> smaller.map(shared => Expr.App(shared, lambda(Expr.App(shared, shared)))),
        // A node and its copy under one more binder, which mean the same.
        2 -> smaller.map(shared => Expr.App(shared, lambda(Expr.App(shared.liftLooseBVars(0, 1), Expr.BVar(0)))))
      )
    }
  }

  /** A random term closed by as many binders as its loose variables need. */
  private val closedTerm: Gen[Expr] = Gen.sized(size => terms(size.min(32))).map { term =>
    (0 until term.looseBVarRange).foldLeft(term)((body, _) => lambda(body))
  }

  // Walking programs

  /** What a frame's slots hold: whether each depends on the frame's argument. */
  final private case class Slots(dependsOnArgument: Vector[Boolean]) {
    def size: Int = dependsOnArgument.size
    def bind(depends: Boolean): Slots = Slots(dependsOnArgument :+ depends)
  }

  /** A violation of an invariant found in a program, if any. */
  private def violation(program: Program): Option[String] = {
    def walk(code: Code, slots: Slots, inAbstraction: Boolean): Either[String, Boolean] = code match {
      case Code.Slot(index) => {
        if index < slots.size then Right(slots.dependsOnArgument(index)) else Left(s"slot $index of ${slots.size}")
      }
      case Code.Share(value, body) => {
        walk(value, slots, inAbstraction).flatMap(depends => walk(body, slots.bind(depends), inAbstraction))
      }
      case compound => {
        val children: List[Either[String, Boolean]] = compound match {
          case Code.Application(function, argument) => {
            List(walk(function, slots, inAbstraction), walk(argument, slots, inAbstraction))
          }
          case Code.Projection(_, _, struct) => List(walk(struct, slots, inAbstraction))
          case Code.Lambda(_, domain, body, _) => {
            walk(domain, slots, inAbstraction) :: closing(body, slots, inAbstraction)
          }
          case Code.Pi(_, domain, body, _) => {
            walk(domain, slots, inAbstraction) :: closing(body, slots, inAbstraction)
          }
          case Code.Let(_, tpe, value, body) => {
            walk(tpe, slots, inAbstraction) :: walk(value, slots, inAbstraction) :: closing(body, slots, inAbstraction)
          }
          case Code.Slot(_) | Code.Share(_, _) => Nil
        }
        val depends = children.foldLeft[Either[String, Boolean]](Right(false)) { (earlier, child) =>
          earlier.flatMap(dependsSoFar => child.map(dependsSoFar || _))
        }
        depends.flatMap { dependsOnArgument =>
          if inAbstraction && !dependsOnArgument then Left(s"code that ignores its binder: $compound")
          else Right(dependsOnArgument)
        }
      }
    }

    def closing(abstraction: Abstraction, slots: Slots, inAbstraction: Boolean): List[Either[String, Boolean]] = {
      val captured = abstraction.captures.map(walk(_, slots, inAbstraction))
      val readSlots = reads(abstraction.body)
      val unread = abstraction.captures.indices.filterNot(readSlots.contains)
      val repeated =
        abstraction.captures.collect { case Code.Slot(index) => index }.groupBy(identity).filter(_._2.size > 1)
      val inner = Slots(Vector.fill(abstraction.captures.size)(false) :+ true)
      val checks =
        if unread.nonEmpty then Left(s"captures never read: $unread")
        else if repeated.nonEmpty then Left(s"one slot captured twice: ${repeated.keys}")
        else walk(abstraction.body, inner, inAbstraction = true).map(_ => false)
      checks :: captured.toList
    }

    walk(program.body, Slots(Vector.fill(program.leaves.size)(false)), inAbstraction = false).left.toOption
  }

  /** The slots of the frame `code` runs in that it reads, directly or through nested captures. */
  private def reads(code: Code): Set[Int] = code match {
    case Code.Slot(index) => Set(index)
    case Code.Application(function, argument) => reads(function) ++ reads(argument)
    case Code.Projection(_, _, struct) => reads(struct)
    case Code.Lambda(_, domain, body, _) => reads(domain) ++ body.captures.flatMap(reads)
    case Code.Pi(_, domain, body, _) => reads(domain) ++ body.captures.flatMap(reads)
    case Code.Let(_, tpe, value, body) => reads(tpe) ++ reads(value) ++ body.captures.flatMap(reads)
    case Code.Share(value, body) => reads(value) ++ reads(body)
  }

  /** How often each share of a frame is read, by the share's slot. */
  private def shareReads(program: Program): List[Int] = {
    def counts(code: Code, next: Int): List[Int] = code match {
      case Code.Share(value, body) => occurrences(body, next) :: counts(value, next) ++ counts(body, next + 1)
      case Code.Application(function, argument) => counts(function, next) ++ counts(argument, next)
      case Code.Projection(_, _, struct) => counts(struct, next)
      case Code.Lambda(_, domain, body, _) => counts(domain, next) ++ inside(body, next)
      case Code.Pi(_, domain, body, _) => counts(domain, next) ++ inside(body, next)
      case Code.Let(_, tpe, value, body) => counts(tpe, next) ++ counts(value, next) ++ inside(body, next)
      case Code.Slot(_) => Nil
    }
    def inside(abstraction: Abstraction, next: Int): List[Int] = {
      abstraction.captures.toList.flatMap(counts(_, next)) ++ counts(abstraction.body, abstraction.captures.size + 1)
    }
    counts(program.body, program.leaves.size)
  }

  /** How often `code` reads `slot` of its own frame, counting each nested capture once. */
  private def occurrences(code: Code, slot: Int): Int = code match {
    case Code.Slot(index) => if index == slot then 1 else 0
    case Code.Application(function, argument) => occurrences(function, slot) + occurrences(argument, slot)
    case Code.Projection(_, _, struct) => occurrences(struct, slot)
    case Code.Lambda(_, domain, body, _) => occurrences(domain, slot) + body.captures.map(occurrences(_, slot)).sum
    case Code.Pi(_, domain, body, _) => occurrences(domain, slot) + body.captures.map(occurrences(_, slot)).sum
    case Code.Let(_, tpe, value, body) => {
      occurrences(tpe, slot) + occurrences(value, slot) + body.captures.map(occurrences(_, slot)).sum
    }
    case Code.Share(value, body) => occurrences(value, slot) + occurrences(body, slot)
  }

  private def abstractions(code: Code): List[Abstraction] = code match {
    case Code.Slot(_) => Nil
    case Code.Application(function, argument) => abstractions(function) ++ abstractions(argument)
    case Code.Projection(_, _, struct) => abstractions(struct)
    case Code.Lambda(_, domain, body, _) => abstractions(domain) ++ inside(body)
    case Code.Pi(_, domain, body, _) => abstractions(domain) ++ inside(body)
    case Code.Let(_, tpe, value, body) => abstractions(tpe) ++ abstractions(value) ++ inside(body)
    case Code.Share(value, body) => abstractions(value) ++ abstractions(body)
  }

  private def inside(abstraction: Abstraction): List[Abstraction] = {
    abstraction :: (abstraction.captures.toList.flatMap(abstractions) ++ abstractions(abstraction.body))
  }

  private def size(code: Code): Int = code match {
    case Code.Slot(_) => 1
    case Code.Application(function, argument) => 1 + size(function) + size(argument)
    case Code.Projection(_, _, struct) => 1 + size(struct)
    case Code.Lambda(_, domain, body, _) => 1 + size(domain) + size(body)
    case Code.Pi(_, domain, body, _) => 1 + size(domain) + size(body)
    case Code.Let(_, tpe, value, body) => 1 + size(tpe) + size(value) + size(body)
    case Code.Share(value, body) => 1 + size(value) + size(body)
  }

  private def size(abstraction: Abstraction): Int = abstraction.captures.map(size).sum + size(abstraction.body)

  // Properties

  property("reading a program back gives its term") {
    Prop.forAll(closedTerm)(term => Program.of(term).term == term)
  }

  property("slots are bound where they are read, captures are exact, and code under a binder mentions it") {
    Prop.forAll(closedTerm)(term => violation(Program.of(term)).fold(Prop.passed)(problem => Prop.falsified :| problem))
  }

  property("a share is read more than once") {
    Prop.forAll(closedTerm)(term => shareReads(Program.of(term)).forall(_ > 1))
  }

  // Examples

  test("an open term is not compiled") {
    intercept[IllegalArgumentException](Program.of(Expr.BVar(0)))
  }

  test("a subterm read twice is bound once") {
    // fun x => f (g x) (g x), with the two `g x` distinct nodes
    val program = Program.of(lambda(apply(f, apply(g, Expr.BVar(0)), apply(g, Expr.BVar(0)))))
    program.body match {
      case Code.Lambda(_, _, body, _) => {
        body.body match {
          case Code.Share(
            Code.Application(Code.Slot(_), Code.Slot(argument)),
            Code.Application(_, Code.Slot(shared))
          ) => {
            assertEquals(argument, body.captures.size)
            assertEquals(shared, body.captures.size + 1)
          }
          case other => fail(s"expected one share around the application: $other")
        }
      }
      case other => fail(s"expected a lambda: $other")
    }
  }

  test("a subterm and its copy under another binder are one slot") {
    // fun x => f (g x) (fun y => g x), the inner `g x` written `g #1`
    val program = Program.of(lambda(apply(f, apply(g, Expr.BVar(0)), lambda(apply(g, Expr.BVar(1))))))
    val inner = inside(program.body match {
      case Code.Lambda(_, _, body, _) => body
      case other => fail(s"expected a lambda: $other")
    })
    inner match {
      case outer :: nested :: Nil => {
        assertEquals(nested.body, Code.Slot(0))
        outer.body match {
          case Code.Share(_, Code.Application(Code.Application(_, Code.Slot(shared)), Code.Lambda(_, _, _, _))) => {
            assertEquals(nested.captures, Vector(Code.Slot(shared)))
          }
          case other => fail(s"expected the copy to capture the share: $other")
        }
      }
      case other => fail(s"expected two abstractions: $other")
    }
  }

  test("a closed subterm under a binder is bound outside it") {
    // fun x => f (g a) x
    val program = Program.of(lambda(apply(f, apply(g, a), Expr.BVar(0))))
    program.body match {
      case Code.Lambda(_, _, body, _) => {
        assertEquals(body.body, Code.Application(Code.Slot(0), Code.Slot(1)))
        body.captures match {
          case Vector(Code.Application(Code.Slot(_), Code.Application(Code.Slot(_), Code.Slot(_)))) => ()
          case other => fail(s"expected `f (g a)` written in the root frame as the only capture: $other")
        }
      }
      case other => fail(s"expected a lambda: $other")
    }
  }

  test("a share is bound where its reads meet, not at the top of its frame") {
    // fun x => f (g x) (f (g (f x)) (g (f x))): `g (f x)` is read twice, both in the last argument
    val twice = apply(g, apply(f, Expr.BVar(0)))
    val program = Program.of(lambda(apply(f, apply(g, Expr.BVar(0)), apply(f, twice, twice))))
    program.body match {
      case Code.Lambda(_, _, body, _) => {
        body.body match {
          case Code.Application(Code.Application(_, _), Code.Share(_, _)) => ()
          case other => fail(s"expected the share inside the last argument: $other")
        }
      }
      case other => fail(s"expected a lambda: $other")
    }
  }

  test("a binder used twice is compiled once") {
    // f (fun x => g x) (fun x => g x), the two lambdas distinct nodes
    val program = Program.of(apply(f, lambda(apply(g, Expr.BVar(0))), lambda(apply(g, Expr.BVar(0)))))
    assertEquals(abstractions(program.body).size, 1)
  }

  test("a binder and its copy under one more binder, its loose variable renumbered, are compiled once") {
    // fun z => f (fun x => g z) (fun w => fun x => g z): the copy reads `z` as #2 where the first reads #1
    val first = lambda(apply(g, Expr.BVar(1)))
    val copy = lambda(lambda(apply(g, Expr.BVar(2))))
    val program = Program.of(lambda(apply(f, first, copy)))
    // `fun z`, `fun w` and one `fun x`
    assertEquals(abstractions(program.body).size, 3)
  }

  test("a term with exponentially many paths compiles to code linear in its nodes") {
    // s₀ = x, sᵢ₊₁ = f sᵢ sᵢ: 2^depth paths through `depth` distinct applications
    val depth = 40
    val shared = (1 to depth).foldLeft(Expr.BVar(0): Expr)((term, _) => apply(f, term, term))
    val term = lambda(shared)
    val program = Program.of(term)
    // Per level: a share, two applications and three slots.
    assert(size(program.body) <= 8 * depth, s"code of size ${size(program.body)}")
    assertEquals(program.term, term)
  }

  test("a slot read at several binder depths reads the shares in its code once per depth") {
    // sᵢ₊₁ = f sᵢ (fun v => sᵢ): sᵢ is read inside sᵢ₊₁ at two depths, and holds sᵢ₋₁ as a share
    val depth = 40
    def nested(base: Expr): Expr = (1 to depth).foldLeft(base)((term, _) => apply(f, term, lambda(term)))
    val closed = nested(a)
    val open = lambda(nested(local.toExpr).abstractOver(Vector(local)))
    assertEquals(Program.of(closed).term, closed)
    assertEquals(Program.of(open).term, open)
  }

  test("a binder entered at shifted depths is read once for each shift of what it captures") {
    // Qⱼ = xⱼ (fun xⱼ₊₁ => xⱼ (C Qⱼ₊₁)) with C Q = Q (fun v => Q (fun v => … Q)), `width` uses of Q:
    // each binder is entered at `width` depths from each entry into the binder around it
    val (levels, width) = (16, 4)
    def over(variable: Local, body: Expr): Expr = {
      Expr.Lambda(variable.name, Expr.prop, body.abstractOver(Vector(variable)), BinderInfo.Default)
    }
    def chain(uses: Expr): Expr = (1 until width).foldLeft(uses)((rest, _) => apply(uses, lambda(rest)))
    def nested(level: Int, variable: Local): Expr = {
      if level == levels then variable.toExpr
      else {
        val next = supply.fresh(Name.of("x"), Expr.prop, BinderInfo.Default)
        apply(variable.toExpr, over(next, apply(variable.toExpr, chain(nested(level + 1, next)))))
      }
    }
    val term = over(local, chain(nested(0, local)))
    assertEquals(Program.of(term).term, term)
  }

  test("nested binders that each read all outer variables capture what they read") {
    // fun x₁ => f (fun x₂ => f (… (fun xₙ => x₁ + … + xₙ)) …), each lambda passed twice
    val depth = 30
    val sum = (1 until depth).foldLeft(Expr.BVar(depth - 1): Expr)((term, index) =>
      apply(f, term, Expr.BVar(depth - 1 - index))
    )
    val term = (0 until depth).foldLeft(sum) { (body, _) =>
      val function = lambda(body)
      apply(g, function, function)
    }
    val program = Program.of(term)
    val all = abstractions(program.body)
    val captures = all.map(_.captures.size).sum
    assertEquals(all.size, depth)
    assertEquals(program.term, term)
    // Each binder captures the partial sum before it, not every outer variable.
    assert(captures <= 5 * depth, s"$captures captures")
  }

  test("a let binds its value as the argument of its body") {
    // let v := g a; f v v
    val term = Expr.Let(Name.of("v"), Expr.prop, apply(g, a), apply(f, Expr.BVar(0), Expr.BVar(0)))
    val program = Program.of(term)
    program.body match {
      case Code.Let(_, _, _, body) => {
        assertEquals(body.body, Code.Application(Code.Application(Code.Slot(0), Code.Slot(1)), Code.Slot(1)))
      }
      case other => fail(s"expected a let: $other")
    }
    assertEquals(program.term, term)
  }

  test("a binder that ignores its variable reads its body from a capture") {
    // fun x => fun y => x
    val term = lambda(lambda(Expr.BVar(1)))
    val program = Program.of(term)
    program.body match {
      case Code.Lambda(_, _, outer, _) => {
        outer.body match {
          case Code.Lambda(_, Code.Slot(_), inner, _) => {
            assertEquals(inner.captures, Vector(Code.Slot(outer.captures.size)))
            assertEquals(inner.body, Code.Slot(0))
          }
          case other => fail(s"expected the inner lambda: $other")
        }
      }
      case other => fail(s"expected a lambda: $other")
    }
    assertEquals(program.term, term)
  }
}
