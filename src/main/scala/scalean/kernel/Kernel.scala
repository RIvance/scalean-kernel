package scalean.kernel

import scalean.kernel.contract.{Admissibility, Admission, KernelConfig, KernelError, KernelScope, MutualDefinitionError}
import scalean.kernel.environment.{ConstantInfo, Declaration, DefinitionSafety, Environment}
import scalean.kernel.inductive.InductiveDeclarations
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.{Expr, LocalSupply}
import scalean.kernel.semantic.Env
import scalean.kernel.typing.Session
import scalean.util.{Duplicates, Result}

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
        case inductive: Declaration.InductiveDeclaration => admission.inductive(inductive)
      }
    }
  }
}

/**
 * The checks of one declaration against `environment` (the reference's `environment::add_*`).
 * One admission serves one declaration; its locals never outlive it.
 */
final private class DeclarationAdmission(environment: Environment, config: KernelConfig, locals: LocalSupply)(
  using scope: KernelScope
) {
  private def session(snapshot: Environment, safety: DefinitionSafety, constant: ConstantInfo): Session = {
    Session(snapshot, config, locals, safety, constant.levelParams)
  }

  /** The name is fresh, the universe parameters are distinct, and the type is a closed type. */
  private def checkHeader(constant: ConstantInfo, session: Session): Unit = {
    Admissibility.ensureFresh(environment, constant.name)
    Admissibility.ensureDistinct(constant.levelParams)
    Admissibility.ensureClosed(constant.name, constant.tpe)
    session.ensureSort(session.check(constant.tpe, Env.empty))
  }

  /** The value is closed and its type is the declared type. */
  private def checkValue(constant: ConstantInfo, value: Expr, session: Session): Unit = {
    Admissibility.ensureClosed(constant.name, value)
    val valueType = session.check(value, Env.empty)
    if !session.isDefEq(valueType, session.evaluate(constant.tpe, Env.empty)) then {
      scope.fail(KernelError.DeclarationTypeMismatch(constant.name, constant.tpe, valueType.term))
    }
  }

  private def admitted(constants: ConstantInfo*): Admission =
    Admission(environment.addAll(constants), constants.toVector)

  def axiom(axiom: ConstantInfo.Axiom): Admission = {
    checkHeader(axiom, session(environment, DefinitionSafety.of(axiom.isUnsafe), axiom))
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
      val checking = session(environment, DefinitionSafety.Safe, definition)
      checkHeader(definition, checking)
      checkValue(definition, definition.body, checking)
      admitted(definition)
    }
  }

  def theorem(theorem: ConstantInfo.Theorem): Admission = {
    val checking = session(environment, DefinitionSafety.Safe, theorem)
    checkHeader(theorem, checking)
    if !checking.isProposition(checking.evaluate(theorem.tpe, Env.empty)) then {
      scope.fail(KernelError.TheoremNotProposition(theorem.name))
    }
    checkValue(theorem, theorem.body, checking)
    admitted(theorem)
  }

  /** As in the reference kernel, the value of an opaque constant is checked in safe mode. */
  def opaque(opaque: ConstantInfo.Opaque): Admission = {
    val checking = session(environment, DefinitionSafety.Safe, opaque)
    checkHeader(opaque, checking)
    checkValue(opaque, opaque.body, checking)
    admitted(opaque)
  }

  /** Unsafe or partial definitions that refer to each other: all types first, then all values. */
  def mutualDefinitions(definitions: List[ConstantInfo.Definition]): Admission = {
    def invalid(reason: MutualDefinitionError): Nothing = scope.fail(KernelError.InvalidMutualDefinitions(reason))
    val first = definitions.headOption.getOrElse(invalid(MutualDefinitionError.EmptyBlock))
    if first.safety == DefinitionSafety.Safe then invalid(MutualDefinitionError.SafeDefinitions)
    if definitions.exists(_.safety != first.safety) then invalid(MutualDefinitionError.MixedSafety)
    if definitions.exists(_.levelParams != first.levelParams) then invalid(MutualDefinitionError.MixedLevelParameters)
    Duplicates.first(definitions.map(_.name)).foreach(duplicate =>
      invalid(MutualDefinitionError.DuplicateName(duplicate))
    )
    val headers = session(environment, first.safety, first)
    definitions.foreach(checkHeader(_, headers))
    val extended = environment.addAll(definitions)
    val values = session(extended, first.safety, first)
    definitions.foreach(definition => checkValue(definition, definition.body, values))
    Admission(extended, definitions.toVector)
  }

  /** The quotient package, once `Eq` is declared as it presupposes. */
  def quotient(): Admission = {
    if environment.isQuotientDeclared then {
      Admission(environment, Vector.empty)
    } else {
      Quotient.checkPrerequisite(environment) match {
        case Result.Err(error) => scope.fail(KernelError.InvalidQuotientPrerequisite(error))
        case Result.Ok(()) => ()
      }
      Admission(Admissibility.declare(environment, Quotient.constants), Quotient.constants.toVector)
    }
  }

  def inductive(declaration: Declaration.InductiveDeclaration): Admission = {
    InductiveDeclarations.admit(environment, declaration, config, locals)
  }
}
