package scalean.kernel.typing

import scala.annotation.tailrec

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope, ProjectionError, ResourceLimit}
import scalean.kernel.environment.{ConstantInfo, DefinitionSafety, Environment}
import scalean.kernel.term.{BinderInfo, Expr, KnownNames, Level, Literal, Local, LocalSupply, Name}
import scalean.util.Memo

/** Whether inference verifies every premise or trusts that the term is well typed. */
enum InferenceMode {
  case Checking, Inferring
}

/**
 * One checking session over an environment snapshot: inference (this class), reduction and
 * conversion, which call each other. A session serves one declaration, or one phase of an
 * inductive declaration, and is confined to one thread.
 *
 * @param levelParams the universe parameters that checked terms may mention, if they are restricted
 */
final class TypeChecker(
  val environment: Environment,
  val config: KernelConfig,
  val locals: LocalSupply,
  val safety: DefinitionSafety,
  val levelParams: Option[List[Name]]
)(using val scope: KernelScope)
  extends Reduction, Conversion {

  /**
   * Inferred types by term, one table per mode. Inference depends only on this session's
   * environment and configuration and on the term; locals carry their types and are unique
   * within the declaration.
   */
  private val inferredTypes: Map[InferenceMode, Memo[Expr, Expr]] =
    InferenceMode.values.map(_ -> Memo[Expr, Expr]()).toMap

  def fail(error: KernelError): Nothing = scope.fail(error)

  /** The type of `term`, verifying that it is well typed. */
  def check(term: Expr): Expr = inferType(term, InferenceMode.Checking)

  /** The type of `term`, which is known to be well typed. */
  def infer(term: Expr): Expr = inferType(term, InferenceMode.Inferring)

  def ensureSort(term: Expr): Expr.Sort = term match {
    case sort: Expr.Sort => sort
    case _ => {
      whnf(term) match {
        case sort: Expr.Sort => sort
        case _ => fail(KernelError.SortExpected(term))
      }
    }
  }

  def ensurePi(term: Expr): Expr.Pi = term match {
    case pi: Expr.Pi => pi
    case _ => {
      whnf(term) match {
        case pi: Expr.Pi => pi
        case _ => fail(KernelError.FunctionExpected(term))
      }
    }
  }

  /** The sort of a term that is a type. */
  def sortOf(tpe: Expr): Expr.Sort = ensureSort(infer(tpe))

  /** Whether the type `tpe` is a proposition: its sort is always `Prop`. */
  def isProposition(tpe: Expr): Boolean = sortOf(tpe).level.isAlwaysZero

  private def checkLevel(level: Level): Unit = {
    levelParams.foreach { declared =>
      level.parameters.find(!declared.contains(_)).foreach(parameter =>
        fail(KernelError.UndeclaredLevelParameter(parameter))
      )
    }
  }

  private def inferType(term: Expr, mode: InferenceMode): Expr = {
    if term.hasLooseBVars then fail(KernelError.LooseBoundVariable(term))
    inferredTypes(mode)(term) {
      term match {
        case Expr.Lit(literal) => inferLiteral(literal)
        case Expr.FVar(local) => local.tpe
        case Expr.BVar(_) => fail(KernelError.LooseBoundVariable(term))
        case Expr.Sort(level) => {
          if mode == InferenceMode.Checking then checkLevel(level)
          Expr.Sort(level.succ)
        }
        case constant: Expr.Const => inferConstant(constant, mode)
        case _: Expr.Lambda => inferLambda(term, mode)
        case _: Expr.Pi => inferPi(term, mode)
        case application: Expr.App => inferApplication(application, mode)
        case _: Expr.Let => inferLet(term, mode)
        case projection: Expr.Projection => inferProjection(projection, mode)
      }
    }
  }

  /*
   * ───────────────── Lit
   * Γ ⊢ ℓ : ℓ.typeName
   */
  private def inferLiteral(literal: Literal): Expr = {
    literal match {
      case Literal.NatValue(value) if !config.admitsNatLiteral(value) => {
        fail(KernelError.ResourceLimitExceeded(ResourceLimit.NatLiteralSize(
          value.byteSize,
          config.natLiteralByteLimit
        )))
      }
      case _ => Expr.Const(literal.typeName, Nil)
    }
  }

  /*
   * c has parameters u⃗ and type T    |ℓ⃗| = |u⃗|
   * ─────────────────────────────────────────── Const
   * Γ ⊢ c.{ℓ⃗} : T[u⃗ := ℓ⃗]
   */
  private def inferConstant(constant: Expr.Const, mode: InferenceMode): Expr = {
    val info = environment.find(constant.name).getOrElse(fail(KernelError.UnknownConstant(constant.name)))
    if info.levelParams.length != constant.levels.length then {
      fail(KernelError.LevelArityMismatch(constant.name, info.levelParams.length, constant.levels.length))
    }
    if mode == InferenceMode.Checking then {
      if info.requiresUnsafeMode && safety != DefinitionSafety.Unsafe then
        fail(KernelError.UnsafeReference(constant.name))
      info match {
        case definition: ConstantInfo.Definition
        if definition.safety == DefinitionSafety.Partial && safety == DefinitionSafety.Safe => {
          fail(KernelError.PartialReference(constant.name))
        }
        case _ => ()
      }
      constant.levels.foreach(checkLevel)
    }
    info.instantiateType(constant.levels)
  }

  /*
   * Γ ⊢ A : Sort ℓ    Γ, x : A ⊢ b : B
   * ──────────────────────────────────── Lambda
   * Γ ⊢ fun (x : A) => b : (x : A) → B
   */
  private def inferLambda(lambda: Expr, mode: InferenceMode): Expr = {
    @tailrec
    def open(term: Expr, binders: Vector[Local]): Expr = term match {
      case Expr.Lambda(name, domain, body, info) => {
        val opened = domain.instantiateReversed(binders.map(_.toExpr))
        if mode == InferenceMode.Checking then ensureSort(inferType(opened, mode))
        open(body, binders :+ locals.fresh(name, opened, info))
      }
      case body => Expr.pis(binders, cheapBetaReduce(inferType(body.instantiateReversed(binders.map(_.toExpr)), mode)))
    }
    open(lambda, Vector.empty)
  }

  /*
   * Γ ⊢ A : Sort ℓ₁    Γ, x : A ⊢ B : Sort ℓ₂
   * ──────────────────────────────────────────── Pi
   * Γ ⊢ (x : A) → B : Sort (imax ℓ₁ ℓ₂)
   */
  private def inferPi(pi: Expr, mode: InferenceMode): Expr = {
    @tailrec
    def open(term: Expr, binders: Vector[Local], domainLevels: Vector[Level]): Expr = term match {
      case Expr.Pi(name, domain, body, info) => {
        val opened = domain.instantiateReversed(binders.map(_.toExpr))
        val level = ensureSort(inferType(opened, mode)).level
        open(body, binders :+ locals.fresh(name, opened, info), domainLevels :+ level)
      }
      case body => {
        val bodyLevel = ensureSort(inferType(body.instantiateReversed(binders.map(_.toExpr)), mode)).level
        Expr.Sort(domainLevels.foldRight(bodyLevel)(Level.imax))
      }
    }
    open(pi, Vector.empty, Vector.empty)
  }

  /*
   * Γ ⊢ f : (x : A) → B    Γ ⊢ a : A′    Γ ⊢ A ≡ A′
   * ───────────────────────────────────────────────── App
   * Γ ⊢ f a : B[x := a]
   */
  private def inferApplication(application: Expr.App, mode: InferenceMode): Expr = mode match {
    case InferenceMode.Checking => {
      val functionType = ensurePi(inferType(application.function, mode))
      val argumentType = inferType(application.argument, mode)
      val accepted = {
        if isEagerReduction(application.argument) then withEagerReduction(isDefEq(argumentType, functionType.domain))
        else isDefEq(argumentType, functionType.domain)
      }
      if !accepted then fail(KernelError.ArgumentTypeMismatch(application, functionType.domain, argumentType))
      functionType.body.instantiateOne(application.argument)
    }
    case InferenceMode.Inferring => {
      val arguments = application.arguments
      // Walks the function's Π telescope, instantiating only when a non-Π has to be reduced.
      @tailrec
      def walk(functionType: Expr, position: Int, instantiatedUpTo: Int): Expr = {
        if position == arguments.size then functionType.instantiateReversed(arguments.slice(instantiatedUpTo, position))
        else
          functionType match {
            case Expr.Pi(_, _, body, _) => walk(body, position + 1, instantiatedUpTo)
            case _ => {
              val pending = arguments.slice(instantiatedUpTo, position)
              walk(ensurePi(functionType.instantiateReversed(pending)).body, position + 1, position)
            }
          }
      }
      walk(inferType(application.head, mode), 0, 0)
    }
  }

  /** `eagerReduce _ _`: its type is compared with eager reduction. */
  private def isEagerReduction(term: Expr): Boolean = {
    term.argumentCount == 2 && term.head.isConstantOf(KnownNames.eagerReduce)
  }

  /*
   * Γ ⊢ T : Sort ℓ    Γ ⊢ v : T′    Γ ⊢ T ≡ T′    Γ, x : T := v ⊢ b : B
   * ──────────────────────────────────────────────────────────────────── Let
   * Γ ⊢ let x : T := v; b : let x : T := v; B
   */
  private def inferLet(binding: Expr, mode: InferenceMode): Expr = {
    @tailrec
    def open(term: Expr, binders: Vector[Local]): Expr = term match {
      case Expr.Let(name, tpe, value, body) => {
        val substitution = binders.map(_.toExpr)
        val (openedType, openedValue) = (tpe.instantiateReversed(substitution), value.instantiateReversed(substitution))
        if mode == InferenceMode.Checking then {
          ensureSort(inferType(openedType, mode))
          val valueType = inferType(openedValue, mode)
          if !isDefEq(valueType, openedType) then fail(KernelError.LetTypeMismatch(name, openedType, valueType))
        }
        open(body, binders :+ locals.freshLet(name, openedType, openedValue))
      }
      case body => {
        val bodyType = cheapBetaReduce(inferType(body.instantiateReversed(binders.map(_.toExpr)), mode))
        Expr.bind(binders, bodyType, scalean.kernel.term.BinderKind.Pi, dropUnusedLets = true)
      }
    }
    open(binding, Vector.empty)
  }

  /*
   * Γ ⊢ e : S p⃗ i⃗    S has one constructor mk : (p⃗ : P⃗) → (f₀ : F₀) → … → S p⃗ i⃗    j < n
   * ─────────────────────────────────────────────────────────────────────────────── Proj
   * Γ ⊢ e.j : Fⱼ[p⃗, e.0, …, e.(j−1)]
   *
   * When `S p⃗ i⃗` is a proposition, the projected field and every earlier field a later field
   * depends on must be propositions: no data is taken out of a proof.
   */
  private def inferProjection(projection: Expr.Projection, mode: InferenceMode): Expr = {
    def invalid(reason: ProjectionError): Nothing = fail(KernelError.InvalidProjection(projection, reason))
    val structureType = whnf(inferType(projection.struct, mode))
    val structure = structureType.headConstant.getOrElse(invalid(ProjectionError.NotAStructure(structureType)))
    if structure.name != projection.structureName then {
      invalid(ProjectionError.StructureMismatch(projection.structureName, structure.name))
    }
    val inductive =
      environment.inductive(structure.name).getOrElse(invalid(ProjectionError.NotAStructure(structureType)))
    val arguments = structureType.arguments
    val constructorName = inductive.constructors match {
      case List(single) if arguments.size == inductive.parameterCount + inductive.indexCount => single
      case _ => invalid(ProjectionError.NotAStructure(structureType))
    }
    val constructor = environment.find(constructorName).getOrElse(fail(KernelError.UnknownConstant(constructorName)))
    def domainAndBody(tpe: Expr): (Expr, Expr) = whnf(tpe) match {
      case Expr.Pi(_, domain, body, _) => (domain, body)
      case _ => invalid(ProjectionError.FieldIndexOutOfRange(projection.fieldIndex))
    }
    val afterParameters =
      arguments.take(inductive.parameterCount).foldLeft(constructor.instantiateType(structure.levels)) {
        (tpe, parameter) =>
          whnf(tpe) match {
            case Expr.Pi(_, _, body, _) => body.instantiateOne(parameter)
            case _ => invalid(ProjectionError.IllFormedConstructor(constructorName))
          }
      }
    val inProposition = isProposition(structureType)
    val fieldType = (0 until projection.fieldIndex).foldLeft(afterParameters) { (tpe, earlier) =>
      val (domain, body) = domainAndBody(tpe)
      if body.hasLooseBVars then {
        if inProposition && !isProposition(domain) then invalid(ProjectionError.DataFromProposition(earlier))
        body.instantiateOne(Expr.Projection(structure.name, earlier, projection.struct))
      } else {
        body
      }
    }
    val (domain, _) = domainAndBody(fieldType)
    if inProposition && !isProposition(domain) then invalid(ProjectionError.DataFromProposition(projection.fieldIndex))
    domain
  }

  /** β-reduces a head λ when that needs no substitution (the reference's `cheap_beta_reduce`). */
  def cheapBetaReduce(term: Expr): Expr = term.head match {
    case function: Expr.Lambda => {
      val arguments = term.arguments
      @tailrec
      def strip(body: Expr, consumed: Int): (Expr, Int) = body match {
        case Expr.Lambda(_, _, inner, _) if consumed < arguments.size => strip(inner, consumed + 1)
        case _ => (body, consumed)
      }
      val (body, consumed) = strip(function, 0)
      body match {
        case Expr.BVar(index) if index < consumed =>
          Expr.applications(arguments(consumed - index - 1), arguments.drop(consumed))
        case _ if !body.hasLooseBVars => Expr.applications(body, arguments.drop(consumed))
        case _ => term
      }
    }
    case _ => term
  }

  /** A fresh local for the binder of a Π type. */
  def localFor(pi: Expr.Pi): Local = locals.fresh(pi.name, pi.domain, pi.info)

  /** A fresh local with an explicit binder. */
  def freshLocal(name: Name, tpe: Expr): Local = locals.fresh(name, tpe, BinderInfo.Default)
}
