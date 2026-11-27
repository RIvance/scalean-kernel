package scalean.kernel

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope, MutualDefinitionError}
import scalean.kernel.environment.{ConstantInfo, Declaration, DefinitionSafety, Environment}
import scalean.kernel.inductive.InductiveDeclarations
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.{Expr, LocalSupply}
import scalean.kernel.typing.TypeChecker
import scalean.util.Result

/** The environment extended by a declaration, and the constants the declaration added, in order. */
final case class Admission(environment: Environment, constants: Vector[ConstantInfo])

/** Admission of declarations: the kernel's single entry point. */
object Kernel {
  def add(environment: Environment, declaration: Declaration, config: KernelConfig): Result[Admission, KernelError] = {
    KernelScope.run {
      val admission = DeclarationAdmission(environment, config, LocalSupply())
      declaration match {
        case Declaration.AxiomDeclaration(axiom) => admission.axiom(axiom)
        case Declaration.DefinitionDeclaration(definition) => admission.definition(definition)
        case Declaration.TheoremDeclaration(theorem) => admission.theorem(theorem)
        case Declaration.OpaqueDeclaration(opaque) => admission.opaque(opaque)
        case Declaration.MutualDefinitionDeclaration(definitions) => admission.mutualDefinitions(definitions)
        case Declaration.QuotientDeclaration => admission.quotient()
        case inductive: Declaration.InductiveDeclaration => {
          val constants = InductiveDeclarations.admit(environment, inductive, config, admission.locals)
          Admission(environment.addAll(constants), constants)
        }
      }
    }
  }
}

/** The checks of one declaration against `environment` (the reference's `environment::add_*`). */
final private case class DeclarationAdmission(environment: Environment, config: KernelConfig, locals: LocalSupply)(
  using scope: KernelScope
) {
  private def session(in: Environment, safety: DefinitionSafety, constant: ConstantInfo): TypeChecker = {
    TypeChecker(in, config, locals, safety, Some(constant.levelParams))
  }

  /** Admitted constants are closed: a free variable has no meaning outside the declaration it came from. */
  private def ensureClosed(constant: ConstantInfo, term: Expr): Unit = {
    if term.hasFreeVariables then scope.fail(KernelError.FreeVariables(constant.name))
  }

  /** The name is fresh, the universe parameters are distinct, and the type is a closed type. */
  private def checkHeader(constant: ConstantInfo, checker: TypeChecker): Unit = {
    if environment.contains(constant.name) then scope.fail(KernelError.AlreadyDeclared(constant.name))
    constant.levelParams.diff(constant.levelParams.distinct).headOption.foreach { duplicate =>
      scope.fail(KernelError.DuplicateLevelParameter(duplicate))
    }
    ensureClosed(constant, constant.tpe)
    checker.ensureSort(checker.check(constant.tpe))
  }

  /** The value is closed and its type is the declared type. */
  private def checkValue(constant: ConstantInfo, value: Expr, checker: TypeChecker): Unit = {
    ensureClosed(constant, value)
    val valueType = checker.check(value)
    if !checker.isDefEq(valueType, constant.tpe) then {
      scope.fail(KernelError.DeclarationTypeMismatch(constant.name, constant.tpe, valueType))
    }
  }

  private def admitted(constants: ConstantInfo*): Admission =
    Admission(environment.addAll(constants), constants.toVector)

  def axiom(axiom: ConstantInfo.Axiom): Admission = {
    val safety = if axiom.isUnsafe then DefinitionSafety.Unsafe else DefinitionSafety.Safe
    checkHeader(axiom, session(environment, safety, axiom))
    admitted(axiom)
  }

  /** Unsafe definitions may refer to themselves, so their value is checked with them declared. */
  def definition(definition: ConstantInfo.Definition): Admission = definition.safety match {
    case DefinitionSafety.Unsafe => {
      checkHeader(definition, session(environment, DefinitionSafety.Unsafe, definition))
      checkValue(definition, definition.body, session(environment.add(definition), DefinitionSafety.Unsafe, definition))
      admitted(definition)
    }
    case DefinitionSafety.Safe | DefinitionSafety.Partial => {
      val checker = session(environment, DefinitionSafety.Safe, definition)
      checkHeader(definition, checker)
      checkValue(definition, definition.body, checker)
      admitted(definition)
    }
  }

  def theorem(theorem: ConstantInfo.Theorem): Admission = {
    val checker = session(environment, DefinitionSafety.Safe, theorem)
    checkHeader(theorem, checker)
    if !checker.isProposition(theorem.tpe) then scope.fail(KernelError.TheoremNotProposition(theorem.name))
    checkValue(theorem, theorem.body, checker)
    admitted(theorem)
  }

  /** As in the reference kernel, the value of an opaque constant is checked in safe mode. */
  def opaque(opaque: ConstantInfo.Opaque): Admission = {
    val checker = session(environment, DefinitionSafety.Safe, opaque)
    checkHeader(opaque, checker)
    checkValue(opaque, opaque.body, checker)
    admitted(opaque)
  }

  /** Unsafe or partial definitions that refer to each other: all types first, then all values. */
  def mutualDefinitions(definitions: List[ConstantInfo.Definition]): Admission = {
    def invalid(reason: MutualDefinitionError): Nothing = scope.fail(KernelError.InvalidMutualDefinitions(reason))
    val first = definitions.headOption.getOrElse(invalid(MutualDefinitionError.EmptyBlock))
    if first.safety == DefinitionSafety.Safe then invalid(MutualDefinitionError.SafeDefinitions)
    if definitions.exists(_.safety != first.safety) then invalid(MutualDefinitionError.MixedSafety)
    if definitions.exists(_.levelParams != first.levelParams) then invalid(MutualDefinitionError.MixedLevelParameters)
    definitions.map(_.name).diff(definitions.map(_.name).distinct).headOption.foreach { duplicate =>
      invalid(MutualDefinitionError.DuplicateName(duplicate))
    }
    val headers = session(environment, first.safety, first)
    definitions.foreach(checkHeader(_, headers))
    val extended = environment.addAll(definitions)
    val values = session(extended, first.safety, first)
    definitions.foreach(definition => checkValue(definition, definition.body, values))
    Admission(extended, definitions.toVector)
  }

  /** The quotient package, once `Eq` is declared as it presupposes. */
  def quotient(): Admission = {
    if environment.isQuotientDeclared then Admission(environment, Vector.empty)
    else {
      Quotient.checkPrerequisite(environment).foreach(error =>
        scope.fail(KernelError.InvalidQuotientPrerequisite(error))
      )
      Quotient.constants.find(constant => environment.contains(constant.name)).foreach { taken =>
        scope.fail(KernelError.AlreadyDeclared(taken.name))
      }
      Admission(environment.addAll(Quotient.constants).withQuotientDeclared, Quotient.constants.toVector)
    }
  }
}
