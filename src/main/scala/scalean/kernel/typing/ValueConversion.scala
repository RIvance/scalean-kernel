package scalean.kernel.typing

import scala.annotation.tailrec

import scalean.kernel.environment.{ReducibilityHints, UnfoldingOrder}
import scalean.kernel.semantic.{Closure, Entry, Env, Head, Origin, SyntacticEquality, SyntacticKey, Thunk, Value}
import scalean.kernel.term.{BinderInfo, Expr, KnownNames, Level, LevelOrder, Literal, Name}
import scalean.util.{MemoSet, UnorderedPair}

/** How conversion treats literal arithmetic and `Bool.true` reflection on terms with free variables. */
enum ConversionMode {

  /** As the reference does by default: only on terms without free variables. */
  case Standard

  /** For the type of an `eagerReduce` argument: also on terms with free variables. */
  case Eager
}

/**
 * Definitional equality on values for a `Session`, following the reference's `is_def_eq_core` step
 * by step: the order of its steps decides which equalities are found and whether checking
 * terminates.
 *
 * Values are in weak head normal form with cheap projections, which is what the reference computes
 * before its remaining steps. Two steps look at the unreduced terms instead, and see them through the
 * origins of thunks: the quick check on syntax, and `Bool.true` reflection, which asks whether a
 * term has free variables.
 *
 * The mode belongs to one query and to the comparisons that query makes itself. Comparisons that
 * evaluation makes (K-like reduction) use `isDefEq`, in standard mode, so evaluation does not depend
 * on the mode; no table has the mode in its key.
 */
trait ValueConversion { self: Session =>

  /**
   * Pairs of terms proven equal, and pairs of applications of one definition whose arguments were
   * found unequal, each side keyed by the term a value stands for (`SyntacticKey`), as the
   * reference keys them by its terms. An equality depends only on the terms and the session's
   * environment, so it holds whenever it was found, for every value of the same terms; the second
   * table only skips repeating a comparison that failed, as the reference's failure cache does.
   */
  private val provenEqual = MemoSet[UnorderedPair[SyntacticKey]]()
  private val unequalArguments = MemoSet[UnorderedPair[SyntacticKey]]()

  private def pair(left: Value, right: Value): UnorderedPair[SyntacticKey] = {
    UnorderedPair(SyntacticKey(left), SyntacticKey(right))
  }

  /** The η-expansion of a function `f` bound by `#1`: `fun x => f x`, whose binder is `#0`. */
  private val appliedToBinder = Expr.App(Expr.BVar(1), Expr.BVar(0))

  /** Definitional equality of two well-typed values in standard mode. */
  def isDefEq(left: Value, right: Value): Boolean = convertible(left, right, ConversionMode.Standard)

  /** Definitional equality of two well-typed values in `mode`. */
  def convertible(left: Value, right: Value, mode: ConversionMode): Boolean = {
    isDefEq(Thunk.ready(left), Thunk.ready(right), mode)
  }

  private def decide(outcome: Outcome)(otherwise: => Boolean): Boolean = outcome match {
    case Outcome.Equal => true
    case Outcome.Different => false
    case Outcome.Undecided => otherwise
  }

  private def levelsEquivalent(left: List[Level], right: List[Level]): Boolean = {
    left.length == right.length && left.lazyZip(right).forall(LevelOrder.isEquivalent)
  }

  /** Definitional equality of two thunks; pairs proven equal other than by syntax are remembered. */
  private def isDefEq(left: Thunk, right: Thunk, mode: ConversionMode): Boolean = {
    SyntacticEquality.equal(left, right) || {
      val equal = isDefEqValues(left, right, mode)
      if equal && (left.force ne right.force) then provenEqual.add(pair(left.force, right.force))
      equal
    }
  }

  private def isDefEqCore(left: Thunk, right: Thunk, mode: ConversionMode): Boolean = {
    SyntacticEquality.equal(left, right) || isDefEqValues(left, right, mode)
  }

  /** The steps of `is_def_eq_core` after the quick check on the unreduced terms. */
  private def isDefEqValues(left: Thunk, right: Thunk, mode: ConversionMode): Boolean = {
    val (leftValue, rightValue) = (left.force, right.force)
    decide(quickIsDefEq(leftValue, rightValue, mode)) {
      reflected(left, right, mode) || decide(proofIrrelevance(leftValue, rightValue, mode)) {
        lazyDelta(leftValue, rightValue, mode) match {
          case Delta.Decided(equal) => equal
          case Delta.Stuck(leftStuck, rightStuck) => isDefEqStuck(leftStuck, rightStuck, mode)
        }
      }
    }
  }

  /** The same terms, earlier proofs, and the cases decided by their shape. */
  private def quickIsDefEq(left: Value, right: Value, mode: ConversionMode): Outcome = {
    if SyntacticEquality.equal(left, right) || provenEqual.contains(pair(left, right)) then {
      Outcome.Equal
    } else {
      (left, right) match {
        case (_: Value.Lambda, _: Value.Lambda) | (_: Value.Pi, _: Value.Pi) => {
          Outcome.of(bindersEqual(Thunk.ready(left), Thunk.ready(right), mode))
        }
        case (Value.Sort(leftLevel), Value.Sort(rightLevel)) =>
          Outcome.of(LevelOrder.isEquivalent(leftLevel, rightLevel))
        case (Value.Lit(leftLiteral), Value.Lit(rightLiteral)) => Outcome.of(leftLiteral == rightLiteral)
        case _ => Outcome.Undecided
      }
    }
  }

  /** Two binders of one kind: the right one's name and information name the variable that opens both. */
  final private case class Binders(
    leftDomain: Thunk,
    leftBody: Closure,
    rightDomain: Thunk,
    rightBody: Closure,
    name: Name,
    info: BinderInfo
  )

  private def binders(left: Value, right: Value): Option[Binders] = (left, right) match {
    case (Value.Lambda(_, leftDomain, leftBody, _), Value.Lambda(name, rightDomain, rightBody, info)) => {
      Some(Binders(leftDomain, leftBody, rightDomain, rightBody, name, info))
    }
    case (Value.Pi(_, leftDomain, leftCodomain, _), Value.Pi(name, rightDomain, rightCodomain, info)) => {
      Some(Binders(leftDomain, leftCodomain, rightDomain, rightCodomain, name, info))
    }
    case _ => None
  }

  /**
   * Two λs or two Πs, binder by binder: the domains, then both bodies at one fresh variable of the
   * right domain's type, until the bodies are no binders of one kind; those are then compared.
   */
  @tailrec
  private def bindersEqual(left: Thunk, right: Thunk, mode: ConversionMode): Boolean = {
    binders(left.force, right.force) match {
      case Some(opened) => {
        if !isDefEq(opened.leftDomain, opened.rightDomain, mode) then false
        else {
          val variable = reference(freshVariable(opened.name, opened.rightDomain, opened.info).local)
          bindersEqual(delayInstance(opened.leftBody, variable), delayInstance(opened.rightBody, variable), mode)
        }
      }
      case None => isDefEq(left, right, mode)
    }
  }

  /*
   * t ≡ Bool.true    when t has no free variables, or in eager mode, and whnf(t) = Bool.true
   */
  /** `Bool.true` reflection, on the unreduced terms: `true` against a term that computes to it. */
  private def reflected(left: Thunk, right: Thunk, mode: ConversionMode): Boolean = {
    standsForConstant(right, KnownNames.boolTrue) &&
    (mode == ConversionMode.Eager || !left.hasFreeVariables) &&
    isConstant(whnf(left.force), KnownNames.boolTrue)
  }

  /** Whether the term a thunk stands for is the constant `name`, unreduced. */
  private def standsForConstant(thunk: Thunk, name: Name): Boolean = thunk.origin match {
    case Origin.Ready(value) => isConstant(value, name)
    case Origin.Delayed(_, term) => term.isConstantOf(name)
    case Origin.Defined(_) => false
  }

  private def isConstant(value: Value, name: Name): Boolean = value match {
    case Value.Applied(Head.Constant(constant, _), arguments) => constant == name && arguments.isEmpty
    case _ => false
  }

  /*
   * Γ ⊢ p : P    Γ ⊢ q : Q    Γ ⊢ P : Prop    Γ ⊢ P ≡ Q
   * ─────────────────────────────────────────────────── Proof-Irrelevance
   * Γ ⊢ p ≡ q
   */
  private def proofIrrelevance(left: Value, right: Value, mode: ConversionMode): Outcome = {
    val leftType = typeOfValue(left)
    if isProposition(leftType) then {
      Outcome.of(isDefEq(Thunk.ready(leftType), Thunk.ready(typeOfValue(right)), mode))
    } else {
      Outcome.Undecided
    }
  }

  // Lazy delta reduction

  @tailrec
  private def lazyDelta(left: Value, right: Value, mode: ConversionMode): Delta[Value] = {
    natOffsets(left, right, mode) match {
      case Outcome.Undecided => {
        natArithmetic(left, right, mode) match {
          case Some(equal) => Delta.Decided(equal)
          case None => {
            deltaStep(left, right, mode) match {
              case DeltaStep.Stuck => Delta.Stuck(left, right)
              case DeltaStep.Equal => Delta.Decided(true)
              case DeltaStep.Different(_, _) => Delta.Decided(false)
              case DeltaStep.Continue(leftNext, rightNext) => lazyDelta(leftNext, rightNext, mode)
            }
          }
        }
      }
      case decided => Delta.Decided(decided == Outcome.Equal)
    }
  }

  /** `zero ≡ zero`, and `succ m ≡ succ n` iff `m ≡ n`, for literals and constructors alike. */
  private def natOffsets(left: Value, right: Value, mode: ConversionMode): Outcome = {
    if natValue(left).exists(_.isZero) && natValue(right).exists(_.isZero) then {
      Outcome.Equal
    } else {
      (natPredecessor(left), natPredecessor(right)) match {
        case (Some(leftPredecessor), Some(rightPredecessor)) => {
          Outcome.of(isDefEqCore(leftPredecessor, rightPredecessor, mode))
        }
        case _ => Outcome.Undecided
      }
    }
  }

  private def natPredecessor(value: Value): Option[Thunk] = value match {
    case Value.Lit(Literal.NatValue(number)) => {
      number.predecessor.map(predecessor => Thunk.ready(Value.Lit(Literal.NatValue(predecessor))))
    }
    case Value.Applied(Head.Constant(name, Nil), Vector(argument)) if name == KnownNames.natSucc => Some(argument)
    case _ => None
  }

  /** The `Nat` extension on either side, for sides without free variables or in eager mode. */
  private def natArithmetic(left: Value, right: Value, mode: ConversionMode): Option[Boolean] = {
    val computes = (isNatComputation(left) || isNatComputation(right)) &&
      (mode == ConversionMode.Eager || !(left.hasFreeVariables || right.hasFreeVariables))
    if !computes then {
      None
    } else {
      reduceNat(left)
        .map(reduced => isDefEqCore(Thunk.ready(reduced), Thunk.ready(right), mode))
        .orElse(reduceNat(right).map(reduced => isDefEqCore(Thunk.ready(left), Thunk.ready(reduced), mode)))
    }
  }

  /** The reducibility hints of the constant at the head of a value, if it unfolds at the levels it is given. */
  private def hintsOf(value: Value): Option[ReducibilityHints] = value match {
    case Value.Applied(Head.Constant(name, levels), _) => {
      environment.find(name).flatMap(_.unfolding).filter(_.levelParams.length == levels.length).map(_.hints)
    }
    case _ => None
  }

  private def unfolding(value: Value): Value = {
    unfold(value).getOrElse(throw IllegalStateException(s"$value has no unfolding"))
  }

  /**
   * One δ step, guided by reducibility hints: unfold the side whose constant comes first, or a
   * reducible projection application against a constant that unfolds, or both sides. Two
   * applications of one definition with a regular hint first compare their arguments; theorems,
   * at the opaque hint, never do. An unfolding is glued to its value, so it is computed once.
   */
  private def deltaStep(left: Value, right: Value, mode: ConversionMode): DeltaStep[Value] = {
    def unfolded(leftNext: Value, rightNext: Value): DeltaStep[Value] = quickIsDefEq(leftNext, rightNext, mode) match {
      case Outcome.Equal => DeltaStep.Equal
      case Outcome.Different => DeltaStep.Different(leftNext, rightNext)
      case Outcome.Undecided => DeltaStep.Continue(leftNext, rightNext)
    }
    (hintsOf(left), hintsOf(right)) match {
      case (None, None) => DeltaStep.Stuck
      case (Some(_), None) => {
        reducedProjectionApplication(right) match {
          case Some(reduced) => unfolded(left, reduced)
          case None => unfolded(unfolding(left), right)
        }
      }
      case (None, Some(_)) => {
        reducedProjectionApplication(left) match {
          case Some(reduced) => unfolded(reduced, right)
          case None => unfolded(left, unfolding(right))
        }
      }
      case (Some(leftHints), Some(rightHints)) => {
        ReducibilityHints.unfoldingOrder(leftHints, rightHints) match {
          case UnfoldingOrder.First => unfolded(unfolding(left), right)
          case UnfoldingOrder.Second => unfolded(left, unfolding(right))
          case UnfoldingOrder.Both => {
            if argumentsEqual(left, right, leftHints, mode) then DeltaStep.Equal
            else unfolded(unfolding(left), unfolding(right))
          }
        }
      }
    }
  }

  /** A projection application that `whnfCoreFull` reduces, reduced. */
  private def reducedProjectionApplication(value: Value): Option[Value] = value match {
    case Value.Applied(Head.Projection(_, _, _), _) => Some(whnfCoreFull(value)).filterNot(_ eq value)
    case _ => None
  }

  /**
   * Two applications of the same definition with a regular hint: their universe levels and
   * arguments (last to first), compared before unfolding, unless this comparison already failed.
   */
  private def argumentsEqual(left: Value, right: Value, hints: ReducibilityHints, mode: ConversionMode): Boolean = {
    (left, right, hints) match {
      case (
        Value.Applied(Head.Constant(leftName, leftLevels), leftArguments),
        Value.Applied(Head.Constant(rightName, rightLevels), rightArguments),
        ReducibilityHints.Regular(_)
      ) if leftName == rightName && leftArguments.nonEmpty && rightArguments.nonEmpty => {
        val compared = pair(left, right)
        !unequalArguments.contains(compared) && {
          val equal =
            levelsEquivalent(leftLevels, rightLevels) &&
            leftArguments.size == rightArguments.size &&
            leftArguments.indices.reverse.forall(index => isDefEq(leftArguments(index), rightArguments(index), mode))
          if !equal then unequalArguments.add(compared)
          equal
        }
      }
      case _ => false
    }
  }

  /**
   * Two projections of the same field: lazy delta on the structures until it decides or gets
   * stuck, then the fields of the structures if both are constructor applications, or else the
   * structures.
   */
  @tailrec
  private def projectionsEqual(
    left: Value,
    right: Value,
    structure: Name,
    field: Int,
    mode: ConversionMode
  ): Boolean = {
    def fieldsOrStructures(leftStruct: Value, rightStruct: Value): Boolean = {
      val fields = for {
        leftField <- projectConstructor(leftStruct, structure, field)
        rightField <- projectConstructor(rightStruct, structure, field)
      } yield (leftField, rightField)
      fields match {
        case Some((leftField, rightField)) => isDefEqCore(leftField, rightField, mode)
        case None => isDefEqCore(Thunk.ready(leftStruct), Thunk.ready(rightStruct), mode)
      }
    }
    deltaStep(left, right, mode) match {
      case DeltaStep.Stuck => fieldsOrStructures(left, right)
      case DeltaStep.Equal => true
      case DeltaStep.Different(leftNext, rightNext) => fieldsOrStructures(leftNext, rightNext)
      case DeltaStep.Continue(leftNext, rightNext) => projectionsEqual(leftNext, rightNext, structure, field, mode)
    }
  }

  // After lazy delta

  private def isDefEqStuck(left: Value, right: Value, mode: ConversionMode): Boolean = {
    sameHead(left, right, mode) || {
      val (leftFull, rightFull) = (whnfCoreFull(left), whnfCoreFull(right))
      if !(leftFull eq left) || !(rightFull eq right) then {
        isDefEqCore(Thunk.ready(leftFull), Thunk.ready(rightFull), mode)
      } else {
        applicationsEqual(left, right, mode) ||
        etaEqual(left, right, mode) ||
        etaEqual(right, left, mode) ||
        structureEtaEqual(left, right, mode) ||
        structureEtaEqual(right, left, mode) ||
        decide(stringLiteralEqual(left, right, mode).orElse(stringLiteralEqual(right, left, mode))) {
          unitLikeEqual(left, right, mode)
        }
      }
    }
  }

  /** The same constant at equivalent levels, the same variable, or projections of one field of equal structures. */
  private def sameHead(left: Value, right: Value, mode: ConversionMode): Boolean = (left, right) match {
    case (Value.Applied(leftHead, leftArguments), Value.Applied(rightHead, rightArguments))
    if leftArguments.isEmpty && rightArguments.isEmpty => {
      (leftHead, rightHead) match {
        case (Head.Constant(leftName, leftLevels), Head.Constant(rightName, rightLevels)) => {
          leftName == rightName && levelsEquivalent(leftLevels, rightLevels)
        }
        case (Head.Free(leftVariable), Head.Free(rightVariable)) => leftVariable == rightVariable
        case (Head.Projection(leftName, leftField, leftStruct), Head.Projection(rightName, rightField, rightStruct))
        if leftName == rightName && leftField == rightField => {
          projectionsEqual(leftStruct.force, rightStruct.force, leftName, leftField, mode)
        }
        case _ => false
      }
    }
    case _ => false
  }

  /** Congruence: equal heads and equal arguments, first to last. */
  private def applicationsEqual(left: Value, right: Value, mode: ConversionMode): Boolean = (left, right) match {
    case (Value.Applied(leftHead, leftArguments), Value.Applied(rightHead, rightArguments))
    if leftArguments.nonEmpty && rightArguments.nonEmpty => {
      leftArguments.size == rightArguments.size &&
      isDefEq(headOf(leftHead), headOf(rightHead), mode) &&
      leftArguments.lazyZip(rightArguments).forall(isDefEq(_, _, mode))
    }
    case _ => false
  }

  private def headOf(head: Head): Thunk = Thunk.ready(Value.Applied(head, Vector.empty))

  /*
   * Γ ⊢ f : (x : A) → B
   * ──────────────────────────── Eta
   * Γ ⊢ (fun x : A => f x) ≡ f
   */
  private def etaEqual(lambda: Value, other: Value, mode: ConversionMode): Boolean = (lambda, other) match {
    case (_: Value.Lambda, _) if !other.isInstanceOf[Value.Lambda] => {
      whnf(typeOfValue(other)) match {
        case Value.Pi(name, domain, _, info) => {
          val body = Closure.Body(Env.empty :+ Entry.Untyped(Thunk.ready(other)), appliedToBinder)
          isDefEq(Thunk.ready(lambda), Thunk.ready(Value.Lambda(name, domain, body, info)), mode)
        }
        case _ => false
      }
    }
    case _ => false
  }

  /*
   * Γ ⊢ e : S p⃗    S is a structure with constructor mk    Γ ⊢ e.i ≡ fᵢ for every field i
   * ──────────────────────────────────────────────────────────────────────────────── Structure-Eta
   * Γ ⊢ e ≡ mk p⃗ f⃗
   */
  private def structureEtaEqual(value: Value, constructed: Value, mode: ConversionMode): Boolean = constructed match {
    case Value.Applied(Head.Constant(name, _), arguments) => {
      environment.constructor(name).exists { constructor =>
        arguments.size == constructor.parameterCount + constructor.fieldCount &&
        environment.isStructureLike(constructor.inductive) &&
        isDefEq(Thunk.ready(typeOfValue(value)), Thunk.ready(typeOfValue(constructed)), mode) &&
        (0 until constructor.fieldCount).forall { field =>
          val projected = delayProjection(Thunk.ready(value), constructor.inductive, field)
          isDefEq(projected, arguments(constructor.parameterCount + field), mode)
        }
      }
    }
    case _ => false
  }

  /** A string literal against a `String.ofList` application: the literal's constructor form. */
  private def stringLiteralEqual(literal: Value, other: Value, mode: ConversionMode): Outcome = (literal, other) match {
    case (Value.Lit(string: Literal.StringValue), Value.Applied(Head.Constant(name, _), Vector(_)))
    if name == KnownNames.stringOfList => {
      val constructed = whnf(evaluate(string.constructorForm, Env.empty))
      Outcome.of(isDefEqCore(Thunk.ready(constructed), Thunk.ready(other), mode))
    }
    case _ => Outcome.Undecided
  }

  /** Values of a structure type whose constructor has no fields are equal when their types are. */
  private def unitLikeEqual(left: Value, right: Value, mode: ConversionMode): Boolean = {
    val leftType = whnf(typeOfValue(left))
    val fieldless = leftType match {
      case Value.Applied(Head.Constant(name, _), _) if environment.isStructureLike(name) => {
        environment.inductive(name).flatMap(_.constructors.headOption).flatMap(environment.constructor).exists {
          _.fieldCount == 0
        }
      }
      case _ => false
    }
    fieldless && isDefEqCore(Thunk.ready(leftType), Thunk.ready(typeOfValue(right)), mode)
  }
}
