package scalean.kernel.typing

import scala.annotation.tailrec
import scala.util.hashing.MurmurHash3

import scalean.kernel.environment.{ReducibilityHints, UnfoldingOrder}
import scalean.kernel.term.{Expr, KnownNames, Level, LevelOrder, Literal, Local, Name}
import scalean.util.Memo

/**
 * An unordered pair of terms. Its hash is symmetric and, unlike a combination such as `xor`, not
 * constant on pairs of terms with equal hashes, so tables of pairs spread evenly.
 */
final private[typing] case class TermPair(first: Expr, second: Expr) {
  override def equals(other: Any): Boolean = other match {
    case that: TermPair => {
      (first == that.first && second == that.second) || (first == that.second && second == that.first)
    }
    case _ => false
  }

  override def hashCode: Int = MurmurHash3.unorderedHash(List(first.hashCode, second.hashCode), MurmurHash3.setSeed)
}

/**
 * Definitional equality for a `TypeChecker` session, following the reference's `is_def_eq_core`:
 * the order of its steps decides which equalities are found and whether checking terminates.
 */
trait Conversion { self: TypeChecker =>

  /**
   * Pairs proven equal, and pairs of applications of one definition whose arguments were found
   * unequal. Both depend only on the session's environment and the terms; the second only skips
   * repeating a comparison that failed.
   */
  private val provenEqual = Memo[TermPair, Unit]()
  private val unequalArguments = Memo[TermPair, Unit]()

  /** A comparison step that decided the question, or not. */
  private enum Outcome {
    case Equal, Different, Undecided

    /** This outcome if it decides the question, otherwise `other`. */
    def orElse(other: => Outcome): Outcome = if this == Undecided then other else this
  }

  private def outcome(equal: Boolean): Outcome = if equal then Outcome.Equal else Outcome.Different

  private def decide(outcome: Outcome)(otherwise: => Boolean): Boolean = outcome match {
    case Outcome.Equal => true
    case Outcome.Different => false
    case Outcome.Undecided => otherwise
  }

  /** Definitional equality; pairs proven equal other than by alpha-equivalence are remembered. */
  def isDefEq(left: Expr, right: Expr): Boolean = {
    left == right || {
      val equal = isDefEqCore(left, right)
      if equal then provenEqual.remember(TermPair(left, right), ())
      equal
    }
  }

  def isDefEqLevels(left: List[Level], right: List[Level]): Boolean = {
    left.length == right.length && left.lazyZip(right).forall(LevelOrder.isEquivalent)
  }

  def isDefEqCore(left: Expr, right: Expr): Boolean = decide(quickIsDefEq(left, right)) {
    val reflected = (!left.hasFreeVariables || isEager) &&
      right.isConstantOf(KnownNames.boolTrue) &&
      whnf(left).isConstantOf(KnownNames.boolTrue)
    reflected || {
      val leftCore = whnfCore(left, ProjectionReduction.Cheap)
      val rightCore = whnfCore(right, ProjectionReduction.Cheap)
      val changed = !(leftCore eq left) || !(rightCore eq right)
      decide(if changed then quickIsDefEq(leftCore, rightCore) else Outcome.Undecided) {
        decide(proofIrrelevance(leftCore, rightCore)) {
          lazyDelta(leftCore, rightCore) match {
            case Delta.Decided(equal) => equal
            case Delta.Stuck(leftStuck, rightStuck) => isDefEqStuck(leftStuck, rightStuck)
          }
        }
      }
    }
  }

  /** Alpha-equivalence, earlier proofs, and the cases decided by their shape. */
  private def quickIsDefEq(left: Expr, right: Expr): Outcome = {
    if left == right || provenEqual.contains(TermPair(left, right)) then Outcome.Equal
    else
      (left, right) match {
        case (_: Expr.Lambda, _: Expr.Lambda) | (_: Expr.Pi, _: Expr.Pi) =>
          outcome(isDefEqBinders(left, right, Vector.empty))
        case (Expr.Sort(leftLevel), Expr.Sort(rightLevel)) => outcome(LevelOrder.isEquivalent(leftLevel, rightLevel))
        case (Expr.Lit(leftLiteral), Expr.Lit(rightLiteral)) => outcome(leftLiteral == rightLiteral)
        case _ => Outcome.Undecided
      }
  }

  /**
   * Two λs or two Πs, binder by binder: domains (when they differ) under the locals opened so far,
   * then the bodies under a fresh local for each binder.
   */
  @tailrec
  private def isDefEqBinders(left: Expr, right: Expr, opened: Vector[Local]): Boolean = (left, right) match {
    case (Expr.Lambda(_, leftDomain, leftBody, _), Expr.Lambda(name, rightDomain, rightBody, info)) => {
      openedDomainsEqual(leftDomain, rightDomain, opened) match {
        case Some(domain) => isDefEqBinders(leftBody, rightBody, opened :+ locals.fresh(name, domain, info))
        case None => false
      }
    }
    case (Expr.Pi(_, leftDomain, leftBody, _), Expr.Pi(name, rightDomain, rightBody, info)) => {
      openedDomainsEqual(leftDomain, rightDomain, opened) match {
        case Some(domain) => isDefEqBinders(leftBody, rightBody, opened :+ locals.fresh(name, domain, info))
        case None => false
      }
    }
    case _ => {
      val substitution = opened.map(_.toExpr)
      isDefEq(left.instantiateReversed(substitution), right.instantiateReversed(substitution))
    }
  }

  /** The right domain opened, if the two domains are equal. */
  private def openedDomainsEqual(leftDomain: Expr, rightDomain: Expr, opened: Vector[Local]): Option[Expr] = {
    val substitution = opened.map(_.toExpr)
    val rightOpened = rightDomain.instantiateReversed(substitution)
    Option.when(
      leftDomain == rightDomain || isDefEq(leftDomain.instantiateReversed(substitution), rightOpened)
    )(rightOpened)
  }

  /*
   * Γ ⊢ p : P    Γ ⊢ q : Q    Γ ⊢ P : Prop    Γ ⊢ P ≡ Q
   * ─────────────────────────────────────────────────── Proof-Irrelevance
   * Γ ⊢ p ≡ q
   */
  private def proofIrrelevance(left: Expr, right: Expr): Outcome = {
    val leftType = infer(left)
    if isProposition(leftType) then outcome(isDefEq(leftType, infer(right))) else Outcome.Undecided
  }

  // Lazy delta reduction

  /** The result of lazy delta reduction: an answer, or two terms neither of which unfolds further. */
  private enum Delta {
    case Decided(equal: Boolean)
    case Stuck(left: Expr, right: Expr)
  }

  /** What one δ step did. */
  private enum DeltaStep {

    /** Unfolded one or both sides, each then reduced by `whnfCore` with cheap projections. */
    case Unfolded(left: Expr, right: Expr)

    /** Found two applications of the same definition with equal levels and arguments. */
    case ArgumentsEqual
  }

  @tailrec
  private def lazyDelta(left: Expr, right: Expr): Delta = {
    natOffsets(left, right) match {
      case Outcome.Undecided => {
        natArithmetic(left, right) match {
          case Some(equal) => Delta.Decided(equal)
          case None => {
            deltaStep(left, right) match {
              case None => Delta.Stuck(left, right)
              case Some(DeltaStep.ArgumentsEqual) => Delta.Decided(true)
              case Some(DeltaStep.Unfolded(leftNext, rightNext)) => {
                quickIsDefEq(leftNext, rightNext) match {
                  case Outcome.Equal => Delta.Decided(true)
                  case Outcome.Different => Delta.Decided(false)
                  case Outcome.Undecided => lazyDelta(leftNext, rightNext)
                }
              }
            }
          }
        }
      }
      case decided => Delta.Decided(decided == Outcome.Equal)
    }
  }

  /** `zero ≡ zero`, and `succ m ≡ succ n` iff `m ≡ n`, for literals and constructors alike. */
  private def natOffsets(left: Expr, right: Expr): Outcome = {
    if natValue(left).exists(_.isZero) && natValue(right).exists(_.isZero) then Outcome.Equal
    else
      (natPredecessor(left), natPredecessor(right)) match {
        case (Some(leftPredecessor), Some(rightPredecessor)) => outcome(isDefEqCore(leftPredecessor, rightPredecessor))
        case _ => Outcome.Undecided
      }
  }

  private def natPredecessor(term: Expr): Option[Expr] = term match {
    case Expr.Lit(Literal.NatValue(value)) =>
      value.predecessor.map(predecessor => Expr.Lit(Literal.NatValue(predecessor)))
    case Expr.App(Expr.Const(name, Nil), argument) if name == KnownNames.natSucc => Some(argument)
    case _ => None
  }

  /** The `Nat` extension on either side, for terms without free variables or in eager mode. */
  private def natArithmetic(left: Expr, right: Expr): Option[Boolean] = {
    if (left.hasFreeVariables || right.hasFreeVariables) && !isEager then None
    else
      reduceNat(left)
        .map(value => isDefEqCore(value, right))
        .orElse(reduceNat(right).map(value => isDefEqCore(left, value)))
  }

  /** One δ step, guided by reducibility hints; `None` when neither side unfolds. */
  private def deltaStep(left: Expr, right: Expr): Option[DeltaStep] = {
    (deltaHead(left), deltaHead(right)) match {
      case (None, None) => None
      case (Some(_), None) => {
        reducedProjectionApplication(right) match {
          case Some(reduced) => Some(DeltaStep.Unfolded(left, reduced))
          case None => Some(DeltaStep.Unfolded(unfold(left), right))
        }
      }
      case (None, Some(_)) => {
        reducedProjectionApplication(left) match {
          case Some(reduced) => Some(DeltaStep.Unfolded(reduced, right))
          case None => Some(DeltaStep.Unfolded(left, unfold(right)))
        }
      }
      case (Some(leftDefinition), Some(rightDefinition)) => {
        ReducibilityHints.unfoldingOrder(leftDefinition.hints, rightDefinition.hints) match {
          case UnfoldingOrder.First => Some(DeltaStep.Unfolded(unfold(left), right))
          case UnfoldingOrder.Second => Some(DeltaStep.Unfolded(left, unfold(right)))
          case UnfoldingOrder.Both => {
            val sameRegular =
              leftDefinition.name == rightDefinition.name &&
              leftDefinition.hints.isInstanceOf[ReducibilityHints.Regular]
            if sameRegular && argumentsEqual(left, right) then Some(DeltaStep.ArgumentsEqual)
            else Some(DeltaStep.Unfolded(unfold(left), unfold(right)))
          }
        }
      }
    }
  }

  private def unfold(term: Expr): Expr = {
    val unfolded =
      unfoldDefinition(term).getOrElse(throw new IllegalStateException(s"no definition at the head of $term"))
    whnfCore(unfolded, ProjectionReduction.Cheap)
  }

  /** A projection application that `whnfCore` reduces, reduced. */
  private def reducedProjectionApplication(term: Expr): Option[Expr] = term.head match {
    case _: Expr.Projection => Some(whnfCore(term)).filterNot(_ eq term)
    case _ => None
  }

  /**
   * Two applications of the same definition: their universe levels and arguments (last to first),
   * compared before unfolding, unless this comparison already failed.
   */
  private def argumentsEqual(left: Expr, right: Expr): Boolean = (left, right) match {
    case (_: Expr.App, _: Expr.App) if !unequalArguments.contains(TermPair(left, right)) => {
      val equal =
        isDefEqLevels(left.headConstant.get.levels, right.headConstant.get.levels) &&
        left.argumentCount == right.argumentCount &&
        left.arguments.lazyZip(right.arguments).toList.reverse.forall(isDefEq)
      if !equal then unequalArguments.remember(TermPair(left, right), ())
      equal
    }
    case _ => false
  }

  /**
   * Two projections of the same field: lazy delta on the structures until it decides or gets
   * stuck, then the fields of the structures if both are constructor applications.
   */
  @tailrec
  private def projectionsEqual(left: Expr, right: Expr, structureName: Name, fieldIndex: Int): Boolean = {
    def projectedOrCompared(leftStruct: Expr, rightStruct: Expr): Boolean = {
      val leftField = projectConstructor(leftStruct, structureName, fieldIndex)
      val rightField = projectConstructor(rightStruct, structureName, fieldIndex)
      leftField.zip(rightField) match {
        case Some((leftValue, rightValue)) => isDefEqCore(leftValue, rightValue)
        case None => isDefEqCore(leftStruct, rightStruct)
      }
    }
    deltaStep(left, right) match {
      case None => projectedOrCompared(left, right)
      case Some(DeltaStep.ArgumentsEqual) => true
      case Some(DeltaStep.Unfolded(leftNext, rightNext)) => {
        quickIsDefEq(leftNext, rightNext) match {
          case Outcome.Equal => true
          case Outcome.Different => projectedOrCompared(leftNext, rightNext)
          case Outcome.Undecided => projectionsEqual(leftNext, rightNext, structureName, fieldIndex)
        }
      }
    }
  }

  // After lazy delta

  private def isDefEqStuck(left: Expr, right: Expr): Boolean = {
    val sameHead = (left, right) match {
      case (Expr.Const(leftName, leftLevels), Expr.Const(rightName, rightLevels)) => {
        leftName == rightName && isDefEqLevels(leftLevels, rightLevels)
      }
      case (Expr.FVar(leftLocal), Expr.FVar(rightLocal)) => leftLocal == rightLocal
      case (Expr.Projection(leftName, leftIndex, leftStruct), Expr.Projection(rightName, rightIndex, rightStruct))
      if leftName == rightName && leftIndex == rightIndex => {
        projectionsEqual(leftStruct, rightStruct, leftName, leftIndex)
      }
      case _ => false
    }
    sameHead || {
      val (leftFull, rightFull) = (whnfCore(left), whnfCore(right))
      if !(leftFull eq left) || !(rightFull eq right) then isDefEqCore(leftFull, rightFull)
      else
        applicationsEqual(left, right) ||
        etaEqual(left, right) ||
        etaEqual(right, left) ||
        structureEtaEqual(left, right) ||
        structureEtaEqual(right, left) ||
        decide(stringLiteralEqual(left, right).orElse(stringLiteralEqual(right, left))) {
          unitLikeEqual(left, right)
        }
    }
  }

  /** Congruence: equal heads and equal arguments, first to last. */
  private def applicationsEqual(left: Expr, right: Expr): Boolean = (left, right) match {
    case (_: Expr.App, _: Expr.App) => {
      left.argumentCount == right.argumentCount &&
      isDefEq(left.head, right.head) &&
      left.arguments.lazyZip(right.arguments).forall(isDefEq)
    }
    case _ => false
  }

  /*
   * Γ ⊢ f : (x : A) → B
   * ──────────────────────────── Eta
   * Γ ⊢ (fun x : A => f x) ≡ f
   */
  private def etaEqual(lambda: Expr, other: Expr): Boolean = (lambda, other) match {
    case (_: Expr.Lambda, _) if !other.isInstanceOf[Expr.Lambda] => {
      whnf(infer(other)) match {
        case Expr.Pi(name, domain, _, info) =>
          isDefEq(lambda, Expr.Lambda(name, domain, Expr.App(other, Expr.BVar(0)), info))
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
  private def structureEtaEqual(term: Expr, constructorApplication: Expr): Boolean = {
    val constructor = constructorApplication.headConstant.flatMap(head => environment.constructor(head.name))
    constructor.exists { constructor =>
      constructorApplication.argumentCount == constructor.parameterCount + constructor.fieldCount &&
      environment.isStructureLike(constructor.inductive) &&
      isDefEq(infer(term), infer(constructorApplication)) && {
        val fields = constructorApplication.arguments.drop(constructor.parameterCount)
        fields.indices.forall(field => isDefEq(Expr.Projection(constructor.inductive, field, term), fields(field)))
      }
    }
  }

  /** A string literal against a `String.ofList` application: the literal's constructor form. */
  private def stringLiteralEqual(literal: Expr, other: Expr): Outcome = (literal, other) match {
    case (Expr.Lit(stringLiteral: Literal.StringValue), Expr.App(function, _))
    if function.isConstantOf(KnownNames.stringOfList) => {
      outcome(isDefEqCore(whnf(stringLiteral.constructorForm), other))
    }
    case _ => Outcome.Undecided
  }

  /** Terms of a structure type whose constructor has no fields are equal when their types are. */
  private def unitLikeEqual(left: Expr, right: Expr): Boolean = {
    val leftType = whnf(infer(left))
    val fieldless = for {
      head <- leftType.headConstant
      if environment.isStructureLike(head.name)
      inductive <- environment.inductive(head.name)
      constructor <- environment.constructor(inductive.constructors.head)
    } yield constructor.fieldCount == 0
    fieldless.contains(true) && isDefEqCore(leftType, infer(right))
  }
}
