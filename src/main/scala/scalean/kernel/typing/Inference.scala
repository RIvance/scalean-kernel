package scalean.kernel.typing

import scala.annotation.tailrec

import scalean.kernel.contract.{KernelError, ResourceLimit}
import scalean.kernel.environment.{ConstantInfo, DefinitionSafety}
import scalean.kernel.semantic.{Closure, Head, Node, Thunk, Value, Variable}
import scalean.kernel.term.{Expr, KnownNames, Level, Literal, Name}

/** Whether inference verifies every premise or trusts that the term is well typed. */
enum InferenceMode {
  case Checking, Inferring
}

/**
 * Type inference on the terms thunks stand for (`infer_type_core`), for a `Session`. In checking
 * mode every premise is verified; in inferring mode the term is trusted to be well typed and only
 * its type is computed. A term is inferred one level at a time, from its node: the types of its
 * children are those their thunks keep (`Thunk.checked`, `Thunk.tpe`), so a subterm the code
 * shares is one thunk and is inferred once in each mode. A variable's type is its own; the type of
 * a thunk made by evaluation is its value's.
 */
trait Inference { self: Session =>

  /** The type of a closed term, verifying that it is well typed. */
  def check(term: Expr): Value = closed(term).checked

  /** The type of a closed term, which is known to be well typed. */
  def inferType(term: Expr): Value = closed(term).tpe

  /** A closed term compiled for this session; `LooseBoundVariable` if it is not closed. */
  private def closed(term: Expr): Thunk = {
    if term.hasLooseBVars then fail(KernelError.LooseBoundVariable(term))
    thunkOf(term)
  }

  private[kernel] def computeType(node: Node): Value = inferNode(node, InferenceMode.Inferring)

  private[kernel] def computeCheckedType(node: Node): Value = inferNode(node, InferenceMode.Checking)

  /** The type a thunk keeps for `mode`. */
  private def typeOf(thunk: Thunk, mode: InferenceMode): Value = mode match {
    case InferenceMode.Checking => thunk.checked
    case InferenceMode.Inferring => thunk.tpe
  }

  /** The rule for the term one level of which is `node`. */
  private def inferNode(node: Node, mode: InferenceMode): Value = node match {
    case Node.Sort(level) => {
      if mode == InferenceMode.Checking then checkLevel(level)
      Value.Sort(level.succ)
    }
    case Node.Constant(name, levels) => inferConstant(name, levels, mode)
    case Node.Lit(literal) => inferLiteral(literal)
    case Node.Free(variable) => variable.tpe.force
    case lambda: Node.Lambda => inferLambda(lambda, mode)
    case pi: Node.Pi => inferPi(pi, mode)
    case Node.Application(function, argument) => inferApplication(node, function, argument, mode)
    case let: Node.Let => inferLet(let, mode)
    case Node.Projection(structure, field, struct) => {
      projectionType(struct, typeOf(struct, mode), structure, field)(node.term)
    }
  }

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

  /*
   * A : Sort ℓ    x : A ⊢ b : B
   * ───────────────────────────────── Lambda
   * fun (x : A) => b : (x : A) → B
   */
  private def inferLambda(lambda: Node.Lambda, mode: InferenceMode): Value = {
    @tailrec
    def open(lambda: Node.Lambda, variables: Vector[Variable]): Value = {
      if mode == InferenceMode.Checking then ensureSort(typeOf(lambda.domain, mode))
      val variable = freshVariable(lambda.name, lambda.domain, lambda.info)
      val body = lambda.body.delayInstance(variable.thunk)
      body.node match {
        case inner: Node.Lambda => open(inner, variables :+ variable)
        case _ => piOver(variables :+ variable, typeOf(body, mode))
      }
    }
    open(lambda, Vector.empty)
  }

  /*
   * A : Sort ℓ₁    x : A ⊢ B : Sort ℓ₂
   * ──────────────────────────────────── Pi
   * (x : A) → B : Sort (imax ℓ₁ ℓ₂)
   */
  private def inferPi(pi: Node.Pi, mode: InferenceMode): Value = {
    @tailrec
    def open(pi: Node.Pi, domainLevels: Vector[Level]): Value = {
      val level = ensureSort(typeOf(pi.domain, mode)).level
      val variable = freshVariable(pi.name, pi.domain, pi.info)
      val body = pi.body.delayInstance(variable.thunk)
      body.node match {
        case inner: Node.Pi => open(inner, domainLevels :+ level)
        case _ => {
          val bodyLevel = ensureSort(typeOf(body, mode)).level
          Value.Sort((domainLevels :+ level).foldRight(bodyLevel)(Level.imax))
        }
      }
    }
    open(pi, Vector.empty)
  }

  /*
   * f : (x : A) → B    a : A′    A ≡ A′
   * ──────────────────────────────────── App
   * f a : B[x := a]
   */
  private def inferApplication(application: Node, function: Thunk, argument: Thunk, mode: InferenceMode): Value = {
    val functionType = ensurePi(typeOf(function, mode))
    if mode == InferenceMode.Checking then {
      val argumentType = typeOf(argument, mode)
      val domain = functionType.domain.force
      val conversion = if isEagerReduction(argument) then ConversionMode.Eager else ConversionMode.Standard
      if !convertible(argumentType, domain, conversion) then {
        fail(KernelError.ArgumentTypeMismatch(application.term, domain.term, argumentType.term))
      }
    }
    functionType.codomain.instance(argument)
  }

  /** `eagerReduce _ _`: its type is compared with eager reduction. */
  private def isEagerReduction(argument: Thunk): Boolean = argument.node match {
    case Node.Application(function, _) => {
      function.node match {
        case Node.Application(head, _) => {
          head.node match {
            case Node.Constant(name, _) => name == KnownNames.eagerReduce
            case _ => false
          }
        }
        case _ => false
      }
    }
    case _ => false
  }

  /*
   * T : Sort ℓ    v : T′    T ≡ T′    x : T := v ⊢ b : B
   * ──────────────────────────────────────────────────── Let
   * let x : T := v; b : let x : T := v; B
   *
   * The type of the whole is evaluated, as every type is: B with v for x, by closing B over x.
   */
  private def inferLet(let: Node.Let, mode: InferenceMode): Value = {
    @tailrec
    def open(let: Node.Let, bindings: Vector[(Variable, Thunk)]): Value = {
      if mode == InferenceMode.Checking then {
        ensureSort(typeOf(let.tpe, mode))
        val valueType = typeOf(let.value, mode)
        if !convertible(valueType, let.tpe.force, ConversionMode.Standard) then {
          fail(KernelError.LetTypeMismatch(let.name, let.tpe.term, valueType.term))
        }
      }
      val variable = definedVariable(let.name, let.tpe, let.value)
      val body = let.body.delayInstance(variable.thunk)
      body.node match {
        case inner: Node.Let => open(inner, bindings :+ (variable -> let.value))
        case _ => {
          (bindings :+ (variable -> let.value)).foldRight(typeOf(body, mode)) { case ((bound, definition), tpe) =>
            Closure.over(bound, tpe).instance(definition)
          }
        }
      }
    }
    open(let, Vector.empty)
  }
}
