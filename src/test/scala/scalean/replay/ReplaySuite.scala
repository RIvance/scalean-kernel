package scalean.replay

import munit.FunSuite

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.contract.{KernelConfig, KernelError}
import scalean.kernel.environment.{
  ConstantInfo, ConstantVal, Declaration, DefinitionSafety, Environment, ReducibilityHints
}
import scalean.kernel.quotient.Quotient
import scalean.source.{DeclarationSource, SourceDeclaration, SourceError}
import scalean.util.Result

final class ReplaySuite extends FunSuite {

  /** A source over declarations held in memory. */
  final private class MemorySource(declarations: Vector[SourceDeclaration]) extends DeclarationSource {
    def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[S, E | SourceError] = {
      Result.foldLeft(declarations, initial)(step)
    }
  }

  private val header = SourceDeclaration.Header("3.1.0", None, None)

  private def replay(declarations: SourceDeclaration*): Result[ReplaySummary, ReplayError | SourceError] = {
    Replay(KernelConfig.default).run(MemorySource(declarations.toVector))
  }

  /** The exported form of an inductive declaration: the constants the kernel derives from it. */
  private def exported(
    declaration: Declaration,
    environment: Environment = Environment.empty
  ): SourceDeclaration.InductiveBlock = {
    val constants = TestKernel.add(environment, declaration).constants
    SourceDeclaration.InductiveBlock(
      constants.collect { case inductive: ConstantInfo.Inductive => inductive },
      constants.collect { case constructor: ConstantInfo.Constructor => constructor },
      constants.collect { case recursor: ConstantInfo.Recursor => recursor }
    )
  }

  private val natBlock = exported(declarations.head)

  test("a source is replayed declaration by declaration") {
    replay(
      header,
      natBlock,
      SourceDeclaration.Constant(ConstantInfo.Axiom(ConstantVal(name("n"), Nil, nat), false))
    ) match {
      case Result.Ok(summary) => assertEquals((summary.declarations, summary.constants), (2L, 5))
      case Result.Err(error) => fail(s"replay failed: $error")
    }
  }

  test("the header comes first and once") {
    assertEquals(replay(natBlock), Result.Err(ReplayError.InvalidStream(StreamProblem.MissingHeader)))
    assertEquals(replay(header, header), Result.Err(ReplayError.InvalidStream(StreamProblem.RepeatedHeader)))
  }

  test("exported derived constants must equal the derived ones") {
    val recursor = natBlock.recursors.head
    val tampered: ConstantInfo.Recursor = recursor.copy(rules = recursor.rules.reverse)
    assertEquals(
      replay(header, natBlock.copy(recursors = Vector(tampered))),
      Result.Err(ReplayError.DerivedMismatch(name("Nat.rec"), List("rules")))
    )
    assertEquals(
      replay(header, natBlock.copy(recursors = Vector.empty)),
      Result.Err(ReplayError.NotExported(name("Nat.rec")))
    )
    val flagged: ConstantInfo.Inductive = natBlock.types.head.copy(isRecursive = false)
    assertEquals(
      replay(header, natBlock.copy(types = Vector(flagged))),
      Result.Err(ReplayError.DerivedMismatch(name("Nat"), List("isRecursive")))
    )
  }

  test("a block's constructors are the ones its types list") {
    assertEquals(
      replay(header, natBlock.copy(constructors = natBlock.constructors.take(1))),
      Result.Err(ReplayError.InvalidStream(StreamProblem.UnexportedConstructor(name("Nat.succ"))))
    )
    assertEquals(
      replay(header, SourceDeclaration.Constant(natBlock.recursors.head)),
      Result.Err(ReplayError.InvalidStream(StreamProblem.OutsideBlock(name("Nat.rec"))))
    )
  }

  test("unsafe definitions are admitted once their mutual block is complete") {
    def unsafe(dotted: String, other: String): SourceDeclaration = {
      val value = lambda("n", nat)(n => const(other)(n))
      SourceDeclaration.Constant(ConstantInfo.Definition(
        ConstantVal(name(dotted), Nil, arrow(nat, nat)),
        value,
        ReducibilityHints.Opaque,
        DefinitionSafety.Unsafe,
        List(name("ping"), name("pong"))
      ))
    }
    assert(replay(header, natBlock, unsafe("ping", "pong"), unsafe("pong", "ping")).isOk)
    assertEquals(
      replay(header, natBlock, unsafe("ping", "pong")),
      Result.Err(ReplayError.InvalidStream(StreamProblem.IncompleteMutualBlock(List(name("pong")))))
    )
  }

  test("quotient constants are the kernel's own") {
    val eqBlock = exported(declarations(1), TestKernel.admit(Environment.empty, declarations.head))
    val quotients = Quotient.constants.map(SourceDeclaration.Constant(_))
    assert(replay((Vector(header, natBlock, eqBlock) ++ quotients)*).isOk)
    val wrong =
      ConstantInfo.Quotient(Quotient.constants.head.constantVal.copy(levelParams = Nil), Quotient.constants.head.kind)
    replay(header, natBlock, eqBlock, SourceDeclaration.Constant(wrong)) match {
      case Result.Err(ReplayError.NonCanonicalQuotient(constant)) => assertEquals(constant, wrong.name)
      case other => fail(s"unexpected outcome $other")
    }
  }

  test("kernel errors name the declaration") {
    val bad = SourceDeclaration.Constant(ConstantInfo.Axiom(ConstantVal(name("bad"), Nil, const("Missing")), false))
    assertEquals(
      replay(header, bad),
      Result.Err(ReplayError.Rejected(name("bad"), KernelError.UnknownConstant(name("Missing"))))
    )
  }
}
