package scalean.kernel

import munit.FunSuite

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{KernelError, MutualDefinitionError, QuotientError}
import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  Declaration,
  DefinitionSafety,
  Environment,
  ReducibilityHints
}
import scalean.kernel.term.{BinderInfo, Expr, LocalSupply}

final class DeclarationSuite extends FunSuite {
  private def rejection(declaration: Declaration): KernelError = TestKernel.rejection(environment, declaration)

  private def unsafeAxiom(dotted: String, tpe: Expr): Declaration = {
    Declaration.AxiomDeclaration(ConstantInfo.Axiom(ConstantVal(name(dotted), Nil, tpe), true))
  }

  private def recursive(dotted: String, safety: DefinitionSafety): ConstantInfo.Definition = {
    val value = lambda("n", nat)(n => const(dotted)(n))
    ConstantInfo.Definition(
      ConstantVal(name(dotted), Nil, arrow(nat, nat)),
      value,
      ReducibilityHints.Opaque,
      safety,
      List(name(dotted))
    )
  }

  test("an admission extends the environment by the declaration's constants") {
    val admission = TestKernel.add(environment, axiom("Q", prop))
    assertEquals(admission.constants.map(_.name), Vector(name("Q")))
    assert(admission.environment.contains(name("Q")))
    assert(!environment.contains(name("Q")))
  }

  test("a value has its declared type") {
    TestKernel.add(environment, definition("three", nat, natural(3)))
    assert(clue(rejection(definition("wrong", nat, prop))).isInstanceOf[KernelError.DeclarationTypeMismatch])
  }

  test("a theorem states a proposition") {
    assertEquals(rejection(theorem("t", nat, zero)), KernelError.TheoremNotProposition(name("t")))
  }

  test("names are fresh, universe parameters distinct and declared") {
    assertEquals(rejection(axiom("Nat", type0)), KernelError.AlreadyDeclared(name("Nat")))
    assertEquals(rejection(axiom("A", sort(u), "u", "u")), KernelError.DuplicateLevelParameter(name("u")))
    assertEquals(rejection(axiom("A", sort(v), "u")), KernelError.UndeclaredLevelParameter(name("v")))
  }

  test("terms are closed and refer to declared constants") {
    val local = LocalSupply().fresh(name("x"), type0, BinderInfo.Default)
    assertEquals(rejection(axiom("A", local.toExpr)), KernelError.FreeVariables(name("A")))
    assertEquals(rejection(axiom("A", Expr.BVar(0))), KernelError.LooseBoundVariable(Expr.BVar(0)))
    assertEquals(rejection(axiom("A", const("Missing"))), KernelError.UnknownConstant(name("Missing")))
  }

  test("safe declarations do not use unsafe constants") {
    val withUnsafe = TestKernel.admit(environment, unsafeAxiom("U", type0))
    assertEquals(TestKernel.rejection(withUnsafe, axiom("A", const("U"))), KernelError.UnsafeReference(name("U")))
  }

  test("only unsafe definitions may refer to themselves, alone or in mutual blocks") {
    TestKernel.add(environment, Declaration.DefinitionDeclaration(recursive("loop", DefinitionSafety.Unsafe)))
    assertEquals(
      rejection(Declaration.DefinitionDeclaration(recursive("loop", DefinitionSafety.Safe))),
      KernelError.UnknownConstant(name("loop"))
    )
    TestKernel.add(
      environment,
      Declaration.MutualDefinitionDeclaration(List(recursive("loop", DefinitionSafety.Partial)))
    )
    assertEquals(
      rejection(Declaration.MutualDefinitionDeclaration(List(recursive("loop", DefinitionSafety.Safe)))),
      KernelError.InvalidMutualDefinitions(MutualDefinitionError.SafeDefinitions)
    )
  }

  test("the quotient package presupposes Eq") {
    assertEquals(
      TestKernel.rejection(Environment.empty, Declaration.QuotientDeclaration),
      KernelError.InvalidQuotientPrerequisite(QuotientError.MissingEq)
    )
    assert(environment.isQuotientDeclared)
  }

  private def definitionOf(dotted: String, value: Expr, safety: DefinitionSafety): Declaration = {
    val constant = ConstantVal(name(dotted), Nil, nat)
    Declaration.DefinitionDeclaration(ConstantInfo.Definition(
      constant,
      value,
      ReducibilityHints.Opaque,
      safety,
      List(name(dotted))
    ))
  }

  test("partial constants are used only by partial and unsafe declarations") {
    val partial = TestKernel.admit(
      environment,
      Declaration.MutualDefinitionDeclaration(List(recursive("loop", DefinitionSafety.Partial)))
    )
    val call = const("loop")(natural(0))
    def rejected(declaration: Declaration): KernelError = TestKernel.rejection(partial, declaration)
    assertEquals(
      rejected(definitionOf("safe", call, DefinitionSafety.Safe)),
      KernelError.PartialReference(name("loop"))
    )
    assertEquals(
      rejected(definitionOf("single", call, DefinitionSafety.Partial)),
      KernelError.PartialReference(name("loop"))
    )
    assertEquals(
      rejected(theorem("t", equality(nat, call, call), refl(nat, call))),
      KernelError.PartialReference(name("loop"))
    )
    TestKernel.add(partial, definitionOf("unsafe", call, DefinitionSafety.Unsafe))
    val caller: ConstantInfo.Definition =
      recursive("caller", DefinitionSafety.Partial).copy(body = lambda("n", nat)(_ => call))
    TestKernel.add(partial, Declaration.MutualDefinitionDeclaration(List(caller)))
  }

  test("unsafe constants are used only by unsafe declarations") {
    val withUnsafe =
      TestKernel.admit(environment, Declaration.DefinitionDeclaration(recursive("spin", DefinitionSafety.Unsafe)))
    val call = const("spin")(natural(0))
    def rejected(declaration: Declaration): KernelError = TestKernel.rejection(withUnsafe, declaration)
    assertEquals(rejected(definitionOf("safe", call, DefinitionSafety.Safe)), KernelError.UnsafeReference(name("spin")))
    val other: ConstantInfo.Definition =
      recursive("other", DefinitionSafety.Partial).copy(body = lambda("n", nat)(_ => call))
    assertEquals(
      rejected(Declaration.MutualDefinitionDeclaration(List(other))),
      KernelError.UnsafeReference(name("spin"))
    )
    TestKernel.add(withUnsafe, definitionOf("unsafe", call, DefinitionSafety.Unsafe))
    TestKernel.add(withUnsafe, unsafeAxiom("U", equality(nat, call, call)))
  }

  test("mutual blocks are non-empty, of one safety and one set of universe parameters, with distinct names") {
    def invalid(definitions: ConstantInfo.Definition*): KernelError = {
      rejection(Declaration.MutualDefinitionDeclaration(definitions.toList))
    }
    val (first, second) = (recursive("first", DefinitionSafety.Unsafe), recursive("second", DefinitionSafety.Partial))
    assertEquals(invalid(), KernelError.InvalidMutualDefinitions(MutualDefinitionError.EmptyBlock))
    assertEquals(invalid(first, second), KernelError.InvalidMutualDefinitions(MutualDefinitionError.MixedSafety))
    val polymorphic: ConstantInfo.Definition =
      first.copy(value = first.value.copy(name = name("third"), levelParams = List(name("u"))))
    assertEquals(
      invalid(first, polymorphic),
      KernelError.InvalidMutualDefinitions(MutualDefinitionError.MixedLevelParameters)
    )
    assertEquals(
      invalid(first, first),
      KernelError.InvalidMutualDefinitions(MutualDefinitionError.DuplicateName(name("first")))
    )
  }
}
