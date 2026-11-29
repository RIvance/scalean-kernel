package scalean.kernel.typing

import scala.annotation.tailrec

import scalean.kernel.contract.{KernelError, ResourceLimit}
import scalean.kernel.environment.{ConstantInfo, ReducibilityHints}
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.{Expr, KnownNames, LevelSubstitution, Literal, Name, Natural}
import scalean.util.{Memo, Result}

/** How the structure of a projection is reduced. */
enum ProjectionReduction {

  /** With `whnf`. */
  case Full

  /** With `whnfCore`, so that `a.i ≡ b.i` can be decided by `a ≡ b` before evaluating either. */
  case Cheap
}

/**
 * Weak head normalization for a `TypeChecker` session: `whnfCore` reduces β, ζ, projections and ι
 * (recursors and quotients) without unfolding definitions; `whnf` adds the `Nat` extension and
 * δ-unfolding.
 */
trait Reduction { self: TypeChecker =>

  /**
   * `whnfCore` results (with full projection reduction) and `whnf` results, by term. Both depend
   * only on the session's environment and the term; `let`-bound locals carry their values.
   * Reduction compares types for K-like recursors, and the eager reduction of `Conversion` only
   * finds more equalities, all valid, so a result found in either mode is a reduct of the term.
   */
  private val coreNormalForms = Memo[Expr, Expr]()
  private val normalForms = Memo[Expr, Expr]()

  /**
   * Definition values and recursor rules with their universe parameters instantiated, by constant
   * and levels (and constructor). An instance depends only on these and on the session's
   * environment; remembering it lets every unfolding and reduction of one instance share it
   * instead of copying the constant's term for each.
   */
  private val valueInstances = Memo[Expr.Const, Expr]()
  private val ruleInstances = Memo[(Expr.Const, Name), Expr]()

  private[typing] def whnfCore(term: Expr): Expr = whnfCore(term, ProjectionReduction.Full)

  private[typing] def whnfCore(term: Expr, projections: ProjectionReduction): Expr = term match {
    case Expr.BVar(_) | Expr.Sort(_) | Expr.Pi(_, _, _, _) | Expr.Const(_, _) | Expr.Lambda(_, _, _, _) | Expr.Lit(_) =>
      term
    case Expr.FVar(local) => local.value.fold(term)(whnfCore(_, projections))
    case _ => coreNormalForms.get(term).getOrElse(reduceCore(term, projections))
  }

  private def reduceCore(term: Expr, projections: ProjectionReduction): Expr = {
    def remembered(result: Expr): Expr = {
      if projections == ProjectionReduction.Full then coreNormalForms.remember(term, result)
      result
    }
    term match {
      case projection: Expr.Projection => {
        remembered(reduceProjection(projection, projections).fold(term)(whnfCore(_, projections)))
      }
      case Expr.Let(_, _, value, body) => remembered(whnfCore(body.instantiateOne(value), projections))
      case _ => {
        val head = term.head
        whnfCore(head, projections) match {
          case lambda: Expr.Lambda => remembered(whnfCore(betaReduce(lambda, term.arguments), projections))
          case reducedHead if reducedHead eq head => reduceIota(term).fold(term)(whnfCore(_, projections))
          case reducedHead => remembered(whnfCore(Expr.applications(reducedHead, term.arguments), projections))
        }
      }
    }
  }

  /** The body under the leading λs of `function`, at most `available` of them, and how many it has. */
  private def underLambdas(function: Expr, available: Int): (Expr, Int) = {
    @tailrec
    def strip(body: Expr, consumed: Int): (Expr, Int) = body match {
      case Expr.Lambda(_, _, inner, _) if consumed < available => strip(inner, consumed + 1)
      case _ => (body, consumed)
    }
    strip(function, 0)
  }

  /*
   * (fun x₁ … xₘ => b) a₁ … aₙ ⇝ b[x⃗ := a⃗] aₖ₊₁ … aₙ    where k = min(m, n)
   */
  private def betaReduce(function: Expr, arguments: Vector[Expr]): Expr = {
    val (body, consumed) = underLambdas(function, arguments.size)
    Expr.applications(body.instantiateReversed(arguments.take(consumed)), arguments.drop(consumed))
  }

  /** β-reduces a head λ when that needs no substitution (the reference's `cheap_beta_reduce`). */
  private[typing] def cheapBetaReduce(term: Expr): Expr = term.head match {
    case function: Expr.Lambda => {
      val arguments = term.arguments
      val (body, consumed) = underLambdas(function, arguments.size)
      body match {
        case Expr.BVar(index) if index < consumed => {
          Expr.applications(arguments(consumed - index - 1), arguments.drop(consumed))
        }
        case _ if !body.hasLooseBVars => Expr.applications(body, arguments.drop(consumed))
        case _ => term
      }
    }
    case _ => term
  }

  /** Weak head normal form: `whnfCore`, then the `Nat` extension or δ-unfolding, repeatedly. */
  def whnf(term: Expr): Expr = term match {
    case Expr.BVar(_) | Expr.Sort(_) | Expr.Pi(_, _, _, _) | Expr.Lit(_) => term
    case Expr.FVar(local) if local.value.isEmpty => term
    case _ => normalForms(term)(normalize(term))
  }

  @tailrec
  private def normalize(term: Expr): Expr = {
    val core = whnfCore(term)
    reduceNat(core) match {
      case Some(value) => value
      case None => {
        deltaHead(core) match {
          case Some(head) => normalize(unfold(core, head))
          case None => core
        }
      }
    }
  }

  // δ

  /** The definition at the head of `term`, when its universe arity matches. */
  private[typing] def deltaHead(term: Expr): Option[DefinitionHead] = {
    term.headConstant.flatMap { head =>
      environment.find(head.name).collect {
        case definition: ConstantInfo.Definition if definition.levelParams.length == head.levels.length => {
          DefinitionHead(head, definition)
        }
      }
    }
  }

  /*
   * c.{ℓ⃗} a⃗ ⇝ v[u⃗ := ℓ⃗] a⃗    where c is a definition with parameters u⃗ and value v
   */
  private[typing] def unfold(term: Expr, head: DefinitionHead): Expr = {
    val body = valueInstances(head.constant) {
      head.definition.body.instantiateLevelParams(LevelSubstitution.of(
        head.definition.levelParams,
        head.constant.levels
      ))
    }
    Expr.applications(body, term.arguments)
  }

  // Projections

  private def reduceProjection(projection: Expr.Projection, projections: ProjectionReduction): Option[Expr] = {
    val struct = projections match {
      case ProjectionReduction.Full => whnf(projection.struct)
      case ProjectionReduction.Cheap => whnfCore(projection.struct, projections)
    }
    projectConstructor(struct, projection.structureName, projection.fieldIndex)
  }

  /*
   * (mk p⃗ f₀ … fₙ₋₁).j ⇝ fⱼ    where mk is a constructor of the projected structure
   */
  private[typing] def projectConstructor(struct: Expr, structureName: Name, fieldIndex: Int): Option[Expr] = {
    val constructorForm = struct match {
      case Expr.Lit(literal: Literal.StringValue) => whnf(literal.constructorForm)
      case _ => struct
    }
    for {
      head <- constructorForm.headConstant
      constructor <- environment.constructor(head.name)
      if constructor.inductive == structureName
      field <- constructorForm.arguments.lift(constructor.parameterCount + fieldIndex)
    } yield field
  }

  // ι: recursors and quotients

  private def reduceIota(application: Expr): Option[Expr] = {
    val quotient = if environment.isQuotientDeclared then Quotient.reduce(application, whnf) else None
    quotient.orElse(reduceRecursor(application))
  }

  /*
   * rec p⃗ m⃗ c⃗ i⃗ (k q⃗ f⃗) a⃗ ⇝ rhs[u⃗ := ℓ⃗] p⃗ m⃗ c⃗ f⃗ a⃗    where rhs is the rule of constructor k
   */
  private def reduceRecursor(application: Expr): Option[Expr] = {
    for {
      head <- application.headConstant
      recursor <- environment.recursor(head.name)
      if recursor.levelParams.length == head.levels.length
      arguments = application.arguments
      givenMajor <- arguments.lift(recursor.majorIndex)
      major = constructorForm(recursor, givenMajor)
      constructor <- major.headConstant
      rule <- recursor.ruleFor(constructor.name)
      fields = major.arguments
      if rule.fieldCount <= fields.size
    } yield {
      val rhs = ruleInstances((head, rule.constructor)) {
        rule.rhs.instantiateLevelParams(LevelSubstitution.of(recursor.levelParams, head.levels))
      }
      val prefix = recursor.parameterCount + recursor.motiveCount + recursor.minorCount
      Expr.applications(
        Expr.applications(Expr.applications(rhs, arguments.take(prefix)), fields.drop(fields.size - rule.fieldCount)),
        arguments.drop(recursor.majorIndex + 1)
      )
    }
  }

  /** The major premise as a constructor application, as far as K, reduction, literals and η make it one. */
  private def constructorForm(recursor: ConstantInfo.Recursor, major: Expr): Expr = {
    val reduced = whnf(if recursor.isK then constructorForK(recursor, major) else major)
    reduced match {
      case Expr.Lit(literal: Literal.NatValue) => literal.constructorForm
      case Expr.Lit(literal: Literal.StringValue) => whnf(literal.constructorForm)
      case _ => expandStructure(recursor, reduced)
    }
  }

  /**
   * K-like reduction: for a recursor of a proposition with one constructor without fields, the
   * major premise is that constructor (applied to the parameters of the major's type) when their
   * types are equal.
   */
  private def constructorForK(recursor: ConstantInfo.Recursor, major: Expr): Expr = {
    val majorType = whnf(infer(major))
    val candidate = for {
      typeHead <- majorType.headConstant
      if recursor.majorInductive.contains(typeHead.name)
      inductive <- environment.inductive(typeHead.name)
      constructorName <- inductive.constructors.headOption
    } yield Expr.applications(
      Expr.Const(constructorName, typeHead.levels),
      majorType.arguments.take(recursor.parameterCount)
    )
    candidate.filter(constructor => isDefEq(majorType, infer(constructor))).getOrElse(major)
  }

  /**
   * Structure η on a major premise: a term of a non-recursive structure type, not a constructor
   * application, becomes `mk p⃗ (e.0) … (e.(n−1))` when the recursor eliminates into every sort.
   * That holds for every type that is not a proposition. A proposition that eliminates into every
   * sort has only proofs as fields, so the projections of a proof are proofs, and the expansion is
   * a proof of the same proposition, equal to the major by proof irrelevance: an opaque proof is
   * taken apart rather than left stuck. A proposition that eliminates only into `Prop` may have
   * data fields, which cannot be projected out of a proof.
   */
  private def expandStructure(recursor: ConstantInfo.Recursor, major: Expr): Expr = {
    recursor.majorInductive match {
      case Some(inductive)
      if recursor.isLargeEliminating && environment.isStructureLike(inductive) && !isConstructorApplication(major) => {
        val majorType = whnf(infer(major))
        if majorType.head.isConstantOf(inductive) then etaExpandStructure(majorType, major) else major
      }
      case _ => major
    }
  }

  private def isConstructorApplication(term: Expr): Boolean = {
    term.headConstant.exists(head => environment.constructor(head.name).isDefined)
  }

  /** `mk p⃗ (e.0) … (e.(n−1))` for a term `e` of structure type `S p⃗`. */
  private def etaExpandStructure(structureType: Expr, term: Expr): Expr = {
    val expanded = for {
      structure <- structureType.headConstant
      inductive <- environment.inductive(structure.name)
      constructorName <- inductive.constructors.headOption
      constructor <- environment.constructor(constructorName)
    } yield {
      val withParameters = Expr.applications(
        Expr.Const(constructorName, structure.levels),
        structureType.arguments.take(constructor.parameterCount)
      )
      Expr.applications(withParameters, (0 until constructor.fieldCount).map(Expr.Projection(structure.name, _, term)))
    }
    expanded.getOrElse(term)
  }

  // The Nat extension

  /** A `Nat` literal or `Nat.zero` as a natural number. */
  private[typing] def natValue(term: Expr): Option[Natural] = term match {
    case Expr.Lit(Literal.NatValue(value)) => Some(value)
    case Expr.Const(name, Nil) if name == KnownNames.natZero => Some(Natural.zero)
    case _ => None
  }

  /** `Nat.succ n` and the operations of `NatOperation` on arguments that reduce to literals. */
  private[typing] def reduceNat(term: Expr): Option[Expr] = term match {
    case Expr.App(Expr.Const(name, Nil), argument) if name == KnownNames.natSucc => {
      natValue(whnf(argument)).map(value => literalOrFail(NatOperation.literal(value.successor, config)))
    }
    case Expr.App(Expr.App(Expr.Const(name, Nil), left), right) => {
      for {
        operation <- NatOperation.named(name)
        leftValue <- natValue(whnf(left))
        rightValue <- natValue(whnf(right))
      } yield literalOrFail(operation.evaluate(leftValue, rightValue, config))
    }
    case _ => None
  }

  private def literalOrFail(result: Result[Expr, ResourceLimit]): Expr = result match {
    case Result.Ok(value) => value
    case Result.Err(limit) => fail(KernelError.ResourceLimitExceeded(limit))
  }
}

/** A definition at the head of a term, with the universe levels the head gives it. */
final private[typing] case class DefinitionHead(constant: Expr.Const, definition: ConstantInfo.Definition) {
  def hints: ReducibilityHints = definition.hints
}
