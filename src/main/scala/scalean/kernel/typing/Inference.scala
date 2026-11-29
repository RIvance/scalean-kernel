package scalean.kernel.typing

import scala.annotation.tailrec

import scalean.kernel.contract.{KernelError, ResourceLimit}
import scalean.kernel.environment.{ConstantInfo, DefinitionSafety}
import scalean.kernel.semantic.{Entry, Env, Head, Origin, Readback, Value, Variable}
import scalean.kernel.term.{BinderKind, Expr, KnownNames, Level, Literal, Name}

/** Whether inference verifies every premise or trusts that the term is well typed. */
enum InferenceMode {
  case Checking, Inferring
}

/**
 * Type inference on terms in environments of values (`infer_type_core`), for a `Session`. In
 * checking mode every premise is verified; in inferring mode the term is trusted to be well typed
 * and only its type is computed. A bound variable's type is its entry's: the declared type of a
 * binder opened by checking, or the value's own type for a binding made by evaluation.
 */
trait Inference { self: Session =>

  /** The type of `term` in `env`, verifying that it is well typed. */
  def check(term: Expr, env: Env): Value = infer(term, env, InferenceMode.Checking)

  /** The type of `term` in `env`, which is known to be well typed. */
  def inferType(term: Expr, env: Env): Value = infer(term, env, InferenceMode.Inferring)

  /**
   * The type of `term` in `env`. The type of a compound term is kept by the thunk of its occurrence
   * (`Thunk.checked`, `Thunk.tpe`), so every occurrence of one term over the same entries is
   * inferred once in each mode.
   */
  private def infer(term: Expr, env: Env, mode: InferenceMode): Value = {
    if term.looseBVarRange > env.size then fail(KernelError.LooseBoundVariable(term))
    term match {
      case Expr.BVar(_) | Expr.FVar(_) | Expr.Sort(_) | Expr.Const(_, _) | Expr.Lit(_) => inferNode(term, env, mode)
      case _ => {
        mode match {
          case InferenceMode.Checking => delay(term, env).checked
          case InferenceMode.Inferring => delay(term, env).tpe
        }
      }
    }
  }

  private[kernel] def computeType(origin: Origin): Value = typeOfOrigin(origin, InferenceMode.Inferring)

  private[kernel] def computeCheckedType(origin: Origin): Value = typeOfOrigin(origin, InferenceMode.Checking)

  /** The type of what a thunk stands for: its term's, a value's own, or a variable's. */
  private def typeOfOrigin(origin: Origin, mode: InferenceMode): Value = origin match {
    case Origin.Delayed(env, term) => inferNode(term, env, mode)
    case Origin.Ready(value) => value.tpe
    case Origin.Defined(variable, _) => variable.tpe.force
  }

  /** The rule for the outermost node of `term`. */
  private def inferNode(term: Expr, env: Env, mode: InferenceMode): Value = term match {
    case Expr.BVar(index) => {
      env.entry(index) match {
        case Entry.Typed(_, tpe) => tpe.force
        case Entry.Untyped(value) => value.tpe
      }
    }
    case Expr.FVar(local) => variableOf(local).tpe.force
    case Expr.Sort(level) => {
      if mode == InferenceMode.Checking then checkLevel(level)
      Value.Sort(level.instantiate(env.levels).succ)
    }
    case Expr.Const(name, levels) => inferConstant(name, levels.map(_.instantiate(env.levels)), mode)
    case Expr.Lit(literal) => inferLiteral(literal)
    case _: Expr.Lambda => inferLambda(term, env, mode)
    case _: Expr.Pi => inferPi(term, env, mode)
    case application: Expr.App => inferApplication(application, env, mode)
    case _: Expr.Let => inferLet(term, env, mode)
    case Expr.Projection(structure, field, struct) => {
      projectionType(delay(struct, env), infer(struct, env, mode), structure, field)(readback(term, env))
    }
  }

  /** `term` in `env` as a term, for diagnostics. */
  private def readback(term: Expr, env: Env): Expr = Readback.readback(delay(term, env))

  private def checkLevel(level: Level): Unit = {
    level.parameters.find(!levelParams.contains(_)).foreach(parameter =>
      fail(KernelError.UndeclaredLevelParameter(parameter))
    )
  }

  /*
   * c has parameters u⃗ and type T    |ℓ⃗| = |u⃗|
   * ─────────────────────────────────────────── Const
   * c.{ℓ⃗} : T[u⃗ := ℓ⃗]
   */
  private def inferConstant(name: Name, levels: List[Level], mode: InferenceMode): Value = {
    val info = environment.find(name).getOrElse(fail(KernelError.UnknownConstant(name)))
    if info.levelParams.length != levels.length then {
      fail(KernelError.LevelArityMismatch(name, info.levelParams.length, levels.length))
    }
    if mode == InferenceMode.Checking then {
      if info.requiresUnsafeMode && safety != DefinitionSafety.Unsafe then fail(KernelError.UnsafeReference(name))
      info match {
        case definition: ConstantInfo.Definition
        if definition.safety == DefinitionSafety.Partial && safety == DefinitionSafety.Safe => {
          fail(KernelError.PartialReference(name))
        }
        case _ => ()
      }
      levels.foreach(checkLevel)
    }
    constantType(info, levels)
  }

  /*
   * ───────────── Lit
   * ℓ : ℓ.typeName
   */
  private def inferLiteral(literal: Literal): Value = literal match {
    case Literal.NatValue(value) if !config.admitsNatLiteral(value) => {
      fail(KernelError.ResourceLimitExceeded(ResourceLimit.NatLiteralSize(value.byteSize, config.natLiteralByteLimit)))
    }
    case _ => Value.Applied(Head.Constant(literal.typeName, Nil), Vector.empty)
  }

  /** A chain of binders opened with fresh variables: the remaining term and the environment under them. */
  final private case class Opened(body: Expr, env: Env, variables: Vector[Variable])

  /*
   * A : Sort ℓ    x : A ⊢ b : B
   * ───────────────────────────────── Lambda
   * fun (x : A) => b : (x : A) → B
   */
  private def inferLambda(lambda: Expr, env: Env, mode: InferenceMode): Value = {
    @tailrec
    def open(term: Expr, inner: Env, variables: Vector[Variable]): Opened = term match {
      case Expr.Lambda(name, domain, body, info) => {
        if mode == InferenceMode.Checking then ensureSort(infer(domain, inner, mode))
        val variable = freshVariable(name, delay(domain, inner), info)
        open(body, inner :+ Entry.Typed(referenceTo(variable), variable.tpe), variables :+ variable)
      }
      case body => Opened(body, inner, variables)
    }
    val opened = open(lambda, env, Vector.empty)
    piOver(opened.variables, infer(opened.body, opened.env, mode))
  }

  /*
   * A : Sort ℓ₁    x : A ⊢ B : Sort ℓ₂
   * ──────────────────────────────────── Pi
   * (x : A) → B : Sort (imax ℓ₁ ℓ₂)
   */
  private def inferPi(pi: Expr, env: Env, mode: InferenceMode): Value = {
    @tailrec
    def open(term: Expr, inner: Env, domainLevels: Vector[Level]): Value = term match {
      case Expr.Pi(name, domain, body, info) => {
        val level = ensureSort(infer(domain, inner, mode)).level
        val variable = freshVariable(name, delay(domain, inner), info)
        open(body, inner :+ Entry.Typed(referenceTo(variable), variable.tpe), domainLevels :+ level)
      }
      case body => {
        val bodyLevel = ensureSort(infer(body, inner, mode)).level
        Value.Sort(domainLevels.foldRight(bodyLevel)(Level.imax))
      }
    }
    open(pi, env, Vector.empty)
  }

  /*
   * f : (x : A) → B    a : A′    A ≡ A′
   * ──────────────────────────────────── App
   * f a : B[x := a]
   */
  private def inferApplication(application: Expr.App, env: Env, mode: InferenceMode): Value = mode match {
    case InferenceMode.Checking => {
      val functionType = ensurePi(infer(application.function, env, mode))
      val argumentType = infer(application.argument, env, mode)
      val domain = functionType.domain.force
      val conversion = if isEagerReduction(application.argument) then ConversionMode.Eager else ConversionMode.Standard
      if !convertible(argumentType, domain, conversion) then {
        fail(KernelError.ArgumentTypeMismatch(
          readback(application, env),
          Readback.readback(domain),
          Readback.readback(argumentType)
        ))
      }
      instance(functionType.codomain, delay(application.argument, env))
    }
    case InferenceMode.Inferring => {
      application.arguments.foldLeft(infer(application.head, env, mode)) { (functionType, argument) =>
        instance(ensurePi(functionType).codomain, delay(argument, env))
      }
    }
  }

  /** `eagerReduce _ _`: its type is compared with eager reduction. */
  private def isEagerReduction(term: Expr): Boolean = {
    term.argumentCount == 2 && term.head.isConstantOf(KnownNames.eagerReduce)
  }

  /*
   * T : Sort ℓ    v : T′    T ≡ T′    x : T := v ⊢ b : B
   * ──────────────────────────────────────────────────── Let
   * let x : T := v; b : let x : T := v; B
   */
  private def inferLet(binding: Expr, env: Env, mode: InferenceMode): Value = {
    @tailrec
    def open(term: Expr, inner: Env, variables: Vector[Variable]): Opened = term match {
      case Expr.Let(name, tpe, value, body) => {
        val (declared, defined) = (delay(tpe, inner), delay(value, inner))
        if mode == InferenceMode.Checking then {
          ensureSort(infer(tpe, inner, mode))
          val valueType = infer(value, inner, mode)
          if !convertible(valueType, declared.force, ConversionMode.Standard) then {
            fail(KernelError.LetTypeMismatch(name, Readback.readback(declared), Readback.readback(valueType)))
          }
        }
        val variable = definedVariable(name, declared, defined)
        open(body, inner :+ Entry.Typed(referenceTo(variable), declared), variables :+ variable)
      }
      case body => Opened(body, inner, variables)
    }
    val opened = open(binding, env, Vector.empty)
    val bodyType = Readback.readback(infer(opened.body, opened.env, mode))
    evaluate(Expr.bind(opened.variables.map(_.local), bodyType, BinderKind.Pi, dropUnusedLets = true), Env.empty)
  }
}
