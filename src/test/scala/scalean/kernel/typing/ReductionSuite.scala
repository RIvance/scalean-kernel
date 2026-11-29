package scalean.kernel.typing

import munit.FunSuite

import scalean.kernel.{KernelAssertions, TestKernel}
import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{KernelError, ProjectionError}
import scalean.kernel.environment.Environment
import scalean.kernel.term.{Expr, Level}
import scalean.util.Result

/** Weak head normalization: literal extensions, projections, recursors, quotients and δ. */
final class ReductionSuite extends FunSuite, KernelAssertions {
  private val binaryOperations =
    List("sub", "div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight", "pow")
  private val predicates = List("beq", "ble")
  private val (charType, stringType) = (const("Char"), const("String"))
  private val relationType = arrow(nat, arrow(nat, prop))

  /**
   * The operations the extension evaluates, declared as axioms: their applications to literals
   * reduce only by the extension.
   */
  val context: Environment = (
    binaryOperations.map(operation => axiom(s"Nat.$operation", arrow(nat, arrow(nat, nat)))) ++
      predicates.map(predicate => axiom(s"Nat.$predicate", arrow(nat, arrow(nat, bool)))) ++
      List(
        axiom("p", prod(nat, nat)),
        axiom("r", arrow(nat, arrow(nat, prop))),
        inductive(
          Nil,
          0,
          inductiveType("Box", prop, "Box.intro" -> pi("n", nat)(_ => pi("h", const("True"))(_ => const("Box"))))
        ),
        axiom("box", const("Box")),
        inductive(
          Nil,
          2,
          inductiveType(
            "And",
            pi("a", prop)(_ => pi("b", prop)(_ => prop)),
            "And.intro" -> implicitPi("a", prop) { a =>
              implicitPi("b", prop)(b => pi("left", a)(_ => pi("right", b)(_ => const("And")(a, b))))
            }
          )
        ),
        axiom("truths", const("And")(const("True"), const("True"))),
        inductive(Nil, 0, inductiveType("Wrapped", prop, "Wrapped.intro" -> arrow(const("True"), const("Wrapped")))),
        inductive(Nil, 0, inductiveType("False", prop)),
        inductive(
          Nil,
          1,
          inductiveType(
            "Accessible",
            pi("r", relationType)(_ => arrow(nat, prop)),
            "Accessible.intro" -> implicitPi("r", relationType) { r =>
              val below = (x: Expr) => pi("y", nat)(y => arrow(r(y, x), const("Accessible")(r, y)))
              pi("x", nat)(x => pi("h", below(x))(_ => const("Accessible")(r, x)))
            }
          )
        ),
        axiom("P", arrow(nat, prop)),
        axiom("Q", arrow(bool, prop)),
        axiom("p₁₀₂₄", const("P")(natural(1024))),
        definition(
          "eagerReduce",
          implicitPi("α", sort(u))(alpha => arrow(alpha, alpha)),
          lambda("α", sort(u))(alpha => lambda("a", alpha)(a => a)),
          "u"
        )
      )
  ).foldLeft(environment)(TestKernel.admit)

  private def operation(name: String, left: BigInt, right: BigInt): Expr = {
    const(s"Nat.$name")(natural(left), natural(right))
  }

  test("every Nat operation evaluates on literals with Lean's semantics") {
    val cases = List(
      ("sub", 3, 5, 0),
      ("sub", 5, 3, 2),
      ("div", 7, 2, 3),
      ("div", 7, 0, 0),
      ("mod", 7, 3, 1),
      ("mod", 7, 0, 7),
      ("gcd", 12, 18, 6),
      ("gcd", 0, 5, 5),
      ("land", 12, 10, 8),
      ("lor", 12, 10, 14),
      ("xor", 12, 10, 6),
      ("shiftLeft", 3, 4, 48),
      ("shiftRight", 48, 4, 3),
      ("pow", 2, 10, 1024),
      ("pow", 0, 0, 1),
      ("pow", 0, 5, 0)
    )
    cases.foreach { (name, left, right, expected) =>
      assertEquals(whnfOf(operation(name, left, right)), natural(expected), clue((name, left, right)))
    }
    assertEquals(whnfOf(operation("pow", 3, 100)), natural(BigInt(3).pow(100)))
    assertEquals(whnfOf(operation("shiftRight", 1, BigInt(2).pow(100))), natural(0))
    assertEquals(whnfOf(operation("beq", 3, 3)), const("Bool.true"))
    assertEquals(whnfOf(operation("beq", 3, 4)), const("Bool.false"))
    assertEquals(whnfOf(operation("ble", 3, 4)), const("Bool.true"))
    assertEquals(whnfOf(operation("ble", 4, 3)), const("Bool.false"))
    assertEquals(whnfOf(succ(natural(41))), natural(42))
  }

  test("the extension applies once the arguments reduce to literals") {
    val reducible = const("Nat.sub")(succ(const("Nat.zero")), const("Nat.add")(natural(1), natural(1)))
    assertEquals(whnfOf(reducible), natural(0))
    val open = const("Nat.sub")(natural(1), Expr.Projection(name("Prod"), 0, const("p")))
    assertEquals(whnfOf(open), open)
  }

  test("pow and shiftLeft are declined, without evaluating, when the result exceeds the bound") {
    val huge = BigInt(10).pow(18)
    List(operation("pow", 2, huge), operation("shiftLeft", 1, huge)).foreach { term =>
      inSession(_.whnf(term)) match {
        case Result.Err(error) => assert(error.isResourceLimit, clue(error))
        case Result.Ok(reduced) => fail(s"$term reduced to $reduced")
      }
    }
    assertEquals(whnfOf(operation("pow", 1, huge)), natural(1))
    assertEquals(whnfOf(operation("shiftLeft", 0, huge)), natural(0))
  }

  test("string literals are String.ofList over their code points") {
    val literal = string("aé😀")
    val characters = listOf(charType, character(97), character(233), character(0x1f600))
    assertConvertible(literal, const("String.ofList")(characters), stringType)
    assertNotConvertible(literal, string("aé"), stringType)
    assertEquals(whnfOf(Expr.Projection(name("String"), 0, literal)), characters)
    val data = const(
      "String.rec",
      one
    )(lambda("s", stringType)(_ => list(charType)), lambda("d", list(charType))(d => d), literal)
    assertEquals(whnfOf(data), characters)
    assertEquals(inSession(_.infer(literal)), Result.Ok(stringType))
  }

  test("projections reduce on constructor applications") {
    val pair = const("Prod.mk", Level.Zero, Level.Zero)(nat, nat, natural(1), natural(2))
    assertEquals(whnfOf(Expr.Projection(name("Prod"), 1, pair)), natural(2))
    assertEquals(inSession(_.check(Expr.Projection(name("Prod"), 0, const("p")))), Result.Ok(nat))
  }

  test("projections are typed by the structure's constructor") {
    def projectionError(projection: Expr): ProjectionError = inSession(_.check(projection)) match {
      case Result.Err(KernelError.InvalidProjection(_, reason)) => reason
      case other => fail(s"unexpected outcome $other")
    }
    assertEquals(projectionError(Expr.Projection(name("Prod"), 2, const("p"))), ProjectionError.FieldIndexOutOfRange(2))
    assert(projectionError(Expr.Projection(name("Nat"), 0, natural(1))).isInstanceOf[ProjectionError.NotAStructure])
    assertEquals(
      projectionError(Expr.Projection(name("Bool"), 0, const("p"))),
      ProjectionError.StructureMismatch(name("Bool"), name("Prod"))
    )
    assertEquals(projectionError(Expr.Projection(name("Box"), 0, const("box"))), ProjectionError.DataFromProposition(0))
    assertEquals(inSession(_.check(Expr.Projection(name("Box"), 1, const("box")))), Result.Ok(const("True")))
  }

  test("recursors on a structure expand a major premise that is not a constructor application") {
    val first = lambda("a", nat)(a => lambda("b", nat)(_ => a))
    val recursion =
      const("Prod.rec", one, Level.Zero, Level.Zero)(nat, nat, lambda("q", prod(nat, nat))(_ => nat), first)
    assertEquals(whnfOf(recursion(const("p"))), Expr.Projection(name("Prod"), 0, const("p")))
    val truth = const("True")
    val proof =
      const("Box.rec")(lambda("b", const("Box"))(_ => truth), lambda("n", nat)(_ => lambda("h", truth)(h => h)))
    assertEquals(whnfOf(proof(const("box"))), proof(const("box")))
  }

  test("a proof of a proposition that eliminates into every sort is taken apart by its projections") {
    // An opaque proof never reduces to a constructor; `casesOn` defined through the recursor, as
    // older Lean versions generate it, must still compute on it.
    val (truth, conjunction) = (const("True"), const("And")(const("True"), const("True")))
    val bothCases = lambda("left", truth)(_ => lambda("right", truth)(_ => natural(1)))
    val recursion = const("And.rec", one)(truth, truth, lambda("t", conjunction)(_ => nat), bothCases)
    assertEquals(whnfOf(recursion(const("truths"))), natural(1))
    assertConvertible(
      recursion(const("truths")),
      recursion(const("And.intro")(truth, truth, const("True.intro"), const("True.intro")))
    )
    val projected = const("And.rec", one)(
      truth,
      truth,
      lambda("t", conjunction)(_ => truth),
      lambda("left", truth)(left => lambda("right", truth)(_ => left))
    )
    assertEquals(whnfOf(projected(const("truths"))), Expr.Projection(name("And"), 0, const("truths")))
  }

  test("a recursor computes on a theorem, which unfolds, and on an opaque proof, which structure η takes apart") {
    val (wrapped, truth) = (const("Wrapped"), const("Bool.true"))
    val unwrapped = const("Wrapped.rec", one)(lambda("w", wrapped)(_ => bool), lambda("h", const("True"))(_ => truth))
    val computation = unwrapped(const("packed"))
    val goal = theorem("unwrapped", equality(bool, computation, truth), refl(bool, computation))
    val packing = const("Wrapped.intro")(const("True.intro"))
    List(theorem("packed", wrapped, packing), opaque("packed", wrapped, packing)).foreach { packed =>
      TestKernel.add(TestKernel.admit(context, packed), goal)
    }
  }

  test("a recursor without structure η computes on a theorem, which unfolds, but not on other proofs") {
    // Accessibility has an index and a recursive field: only a theorem's value, a constructor
    // application, lets its recursor reduce.
    val never = lambda("y", nat)(_ => lambda("x", nat)(_ => const("False")))
    val accessible = (x: Expr) => const("Accessible")(never, x)
    // fun y (h : never y 0) => False.rec (fun _ => Accessible never y) h
    val absurd = lambda("y", nat) { y =>
      val conclusion = lambda("f", const("False"))(_ => accessible(y))
      lambda("h", never(y, zero))(h => const("False.rec", Level.Zero)(conclusion, h))
    }
    val proof = const("Accessible.intro")(never, zero, absurd)
    val minor = lambda("x", nat) { x =>
      val below = pi("y", nat)(y => arrow(never(y, x), accessible(y)))
      lambda("h", below)(_ => lambda("ih", pi("y", nat)(y => arrow(never(y, x), bool)))(_ => const("Bool.true")))
    }
    val motive = lambda("a", nat)(a => lambda("t", accessible(a))(_ => bool))
    val recursion = const("Accessible.rec", one)(never, motive, minor, zero, const("accessibleZero"))
    val goal = theorem("computed", equality(bool, recursion, const("Bool.true")), refl(bool, recursion))
    TestKernel.add(TestKernel.admit(context, theorem("accessibleZero", accessible(zero), proof)), goal)
    val stuck = List(opaque("accessibleZero", accessible(zero), proof), axiom("accessibleZero", accessible(zero)))
    stuck.foreach { declaration =>
      val error = TestKernel.rejection(TestKernel.admit(context, declaration), goal)
      assert(clue(error).isInstanceOf[KernelError.DeclarationTypeMismatch])
    }
  }

  test("quotient eliminators compute on Quot.mk") {
    val relation = const("r")
    val element = const("Quot.mk", one)(nat, relation, natural(3))
    val beta = lambda("q", const("Quot", one)(nat, relation))(_ => const("True"))
    val motiveProof = lambda("a", nat)(_ => const("True.intro"))
    val induction = const("Quot.ind", one)(nat, relation, beta, motiveProof, element)
    assertEquals(whnfOf(induction), const("True.intro"))
    val stuck = const("Quot.ind", one)(nat, relation, beta, motiveProof)
    assertEquals(whnfOf(stuck), stuck)
  }

  /** `eagerReduce.{0} (tpe) (proof)`, or the proof alone. */
  private def argument(tpe: Expr, proof: Expr, eager: Boolean): Expr = {
    if eager then const("eagerReduce", Level.Zero)(tpe, proof) else proof
  }

  test("an eagerReduce argument has its type compared with arithmetic under local definitions") {
    // let y := 2; (fun (h : P (y ^ 10)) => h) p₁₀₂₄
    def proof(eager: Boolean): Expr = let("y", nat, natural(2)) { y =>
      val expected = const("P")(const("Nat.pow")(y, natural(10)))
      lambda("h", expected)(h => h)(argument(const("P")(natural(1024)), const("p₁₀₂₄"), eager))
    }
    val claim = const("P")(natural(1024))
    TestKernel.add(context, theorem("eager", claim, proof(eager = true)))
    assert(
      clue(TestKernel.rejection(context, theorem("lazy", claim, proof(eager = false))))
        .isInstanceOf[KernelError.ArgumentTypeMismatch]
    )
  }

  test("an eagerReduce argument has Bool.true decided by reduction under local definitions") {
    // let y := 2; fun (x : Q (y ^ 10 ≤ 2000)) => (fun (h : Q true) => h) x
    val bound = (base: Expr) => const("Nat.ble")(const("Nat.pow")(base, natural(10)), natural(2000))
    def proof(eager: Boolean): Expr = let("y", nat, natural(2)) { y =>
      val assumption = const("Q")(bound(y))
      lambda("x", assumption)(x => lambda("h", const("Q")(const("Bool.true")))(h => h)(argument(assumption, x, eager)))
    }
    val claim = arrow(const("Q")(bound(natural(2))), const("Q")(const("Bool.true")))
    TestKernel.add(context, theorem("eager", claim, proof(eager = true)))
    assert(
      clue(TestKernel.rejection(context, theorem("lazy", claim, proof(eager = false))))
        .isInstanceOf[KernelError.ArgumentTypeMismatch]
    )
  }

  test("closed terms are decided by arithmetic and reflection without eager reduction") {
    assertConvertible(const("Nat.ble")(natural(3), natural(4)), const("Bool.true"), bool)
    assertConvertible(const("Nat.pow")(natural(2), natural(10)), natural(1024))
  }
}
