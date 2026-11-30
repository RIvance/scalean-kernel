package scalean.kernel.semantic

import scala.annotation.tailrec

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope, ResourceLimit}
import scalean.kernel.environment.{
  ConstantInfo,
  ConstructorArguments,
  Environment,
  InductiveArguments,
  RecursorArguments
}
import scalean.kernel.quotient.{Quotient, QuotientElimination}
import scalean.kernel.term.{
  BinderInfo, Expr, KnownNames, Level, LevelSubstitution, Literal, Local, LocalSupply, Name, Natural
}
import scalean.util.{Memo, Result}

/**
 * The typing judgements of the session that evaluation and values rely on. Values and thunks keep
 * the types computed here (`Value.tpe`, `Thunk.tpe`, `Thunk.checked`); K-like reduction compares
 * the type of a major premise with that of a constructor application, and structure η reads the
 * structure off the type of a major premise.
 */
trait Judgements {

  /** The type of a well-typed value, which `Value.tpe` keeps. */
  private[kernel] def computeType(value: Value): Value

  /** The type of the term a thunk stands for, found without forcing it, which `Thunk.tpe` keeps. */
  private[kernel] def computeType(origin: Origin): Value

  /** The type of the term a thunk stands for, verifying it, which `Thunk.checked` keeps. */
  private[kernel] def computeCheckedType(origin: Origin): Value

  /** Definitional equality of two well-typed values. */
  def isDefEq(left: Value, right: Value): Boolean
}

/**
 * Evaluation of terms into values, and weak head normalization of values, for one checking session:
 * an environment, the configuration, the locals of the declaration, and the session's typing
 * judgements. Every value and thunk it makes belongs to it (`Value.session`, `Thunk.session`) and
 * keeps what is computed from it here.
 *
 * Evaluation is `whnf_core` with cheap projections: β by environment extension, ζ, ι on recursors
 * and quotients (with `whnf` of the major premise), and projections of constructor applications.
 * Arguments are evaluated when they are needed, at most once. `whnf` adds the projections of
 * structures that reduce only with δ, the `Nat` extension, and δ: a constant application keeps its
 * rigid form, and its unfolding is computed only when asked for.
 *
 * Evaluation assumes well-typed input, as the reference's reductions do: every term it evaluates
 * has been checked, or derives from checked terms by reduction.
 */
abstract class Evaluator(environment: Environment, config: KernelConfig, locals: LocalSupply)(
  using scope: KernelScope
) extends Judgements {

  /** The session of every value and thunk made here. */
  private[kernel] given Evaluator = this

  /**
   * The thunk of each compound term evaluated, by occurrence (`Occurrence`): evaluation reads only
   * the term, the entries of its loose bound variables and the universe instantiation. Occurrences
   * of one term over the same entries, in any environment and under any binders, share one thunk
   * and are evaluated at most once.
   */
  private val delayed = Memo[Occurrence, Thunk]()

  /**
   * The values of constants and of recursor rules at given levels, by constant and levels (and
   * constructor). An instance depends only on these and on the session's environment: no object
   * stands for a constant at given levels, since a head is made at each occurrence.
   */
  private val instances = Memo[(Name, List[Level]), Value]()
  private val ruleInstances = Memo[(Name, List[Level], Name), Value]()

  // Evaluation

  /** The value of `term`, whose bound variables `env` binds. */
  def evaluate(term: Expr, env: Env): Value = term match {
    case Expr.BVar(index) => env.entry(index).value.force
    case Expr.FVar(local) => reference(local).force
    case Expr.Sort(level) => Value.Sort(level.instantiate(env.levels))
    case Expr.Const(name, levels) => {
      Value.Applied(Head.Constant(name, levels.map(_.instantiate(env.levels))), Vector.empty)
    }
    case Expr.Lit(literal) => Value.Lit(literal)
    case _ => delay(term, env).force
  }

  /** `term` in `env`, evaluated when forced. */
  def delay(term: Expr, env: Env): Thunk = term match {
    case Expr.BVar(index) => env.entry(index).value
    case Expr.FVar(local) => reference(local)
    case Expr.Sort(_) | Expr.Const(_, _) | Expr.Lit(_) => Thunk.ready(evaluate(term, env))
    case _ => delayed(Occurrence.of(term, env))(Thunk.delayed(term, env))
  }

  /**
   * The variable of a local of the checking context: its type and definition are the local's own,
   * as thunks shared with every occurrence of the same terms.
   */
  def variableOf(local: Local): Variable = {
    Variable(local, delay(local.tpe, Env.empty), local.value.map(delay(_, Env.empty)))
  }

  /**
   * A variable for a binder opened by inference: a fresh local of the declaration, whose syntactic
   * type is the read-back `tpe`.
   */
  def freshVariable(name: Name, tpe: Thunk, info: BinderInfo): Variable = {
    Variable(locals.fresh(name, tpe.term, info), tpe, None)
  }

  /** A variable for a `let` opened by inference: a fresh `let`-bound local of the declaration. */
  def definedVariable(name: Name, tpe: Thunk, definition: Thunk): Variable = {
    Variable(locals.freshLet(name, tpe.term, definition.term), tpe, Some(definition))
  }

  /** The thunk a local stands for: a variable, or, for a `let`-bound local, its ζ-reducible definition. */
  def reference(local: Local): Thunk = referenceTo(variableOf(local))

  /** The thunk a variable stands for: itself, or, for a `let`-bound one, its ζ-reducible definition. */
  def referenceTo(variable: Variable): Thunk = variable.definition match {
    case Some(definition) => Thunk.defined(variable, definition)
    case None => Thunk.ready(Value.Applied(Head.Free(variable), Vector.empty))
  }

  /** The value of a delayed term, which `Thunk.force` keeps. */
  private[semantic] def computeValue(term: Expr, env: Env): Value = term match {
    case Expr.App(_, _) => {
      term.arguments.foldLeft(evaluate(term.head, env))((function, argument) => apply(function, delay(argument, env)))
    }
    case Expr.Lambda(name, domain, body, info) => Value.Lambda(name, delay(domain, env), Closure.Body(env, body), info)
    case Expr.Pi(name, domain, body, info) => Value.Pi(name, delay(domain, env), Closure.Body(env, body), info)
    case Expr.Let(_, _, value, body) => evaluate(body, env :+ Entry.Untyped(delay(value, env)))
    case Expr.Projection(structure, field, struct) => project(delay(struct, env), structure, field)
    case Expr.BVar(_) | Expr.FVar(_) | Expr.Sort(_) | Expr.Const(_, _) | Expr.Lit(_) => evaluate(term, env)
  }

  /** The body of `closure` with its binder instantiated by `argument`. */
  def instance(closure: Closure, argument: Thunk): Value = closure match {
    case Closure.Body(env, term) => evaluate(term, env :+ Entry.Untyped(argument))
  }

  /** The body of `closure` with its binder instantiated by `argument`, evaluated when forced. */
  def delayInstance(closure: Closure, argument: Thunk): Thunk = closure match {
    case Closure.Body(env, term) => delay(term, env :+ Entry.Untyped(argument))
  }

  /*
   * (fun x => b) a ⇝ b[x := a]                 β
   * rec p⃗ m⃗ c⃗ i⃗ (k q⃗ f⃗) ⇝ rhs p⃗ m⃗ c⃗ f⃗        ι, once the major premise is supplied
   */
  def apply(function: Value, argument: Thunk): Value = function match {
    case Value.Lambda(_, _, body, _) => instance(body, argument)
    case Value.Applied(head, arguments) => reduceElimination(head, arguments :+ argument)
    case Value.Sort(_) | Value.Pi(_, _, _, _) | Value.Lit(_) => {
      throw IllegalStateException(s"$function is applied to an argument")
    }
  }

  /*
   * (mk p⃗ f₀ … fₙ₋₁).j ⇝ fⱼ    where mk is a constructor of the projected structure
   */
  /** The projection of a structure, reduced when the structure is a constructor application without δ. */
  def project(struct: Thunk, structure: Name, field: Int): Value = {
    projectConstructor(struct.force, structure, field) match {
      case Some(value) => value.force
      case None => Value.Applied(Head.Projection(structure, field, struct), Vector.empty)
    }
  }

  /** `struct.field` as a thunk, projected when forced. */
  def delayProjection(struct: Thunk, structure: Name, field: Int): Thunk = {
    delay(Expr.Projection(structure, field, Expr.BVar(0)), Env.empty :+ Entry.Untyped(struct))
  }

  /** The field of a constructor application of `structure`; a string literal counts as its constructor form. */
  def projectConstructor(struct: Value, structure: Name, field: Int): Option[Thunk] = {
    val constructed = struct match {
      case Value.Lit(literal: Literal.StringValue) => evaluate(literal.constructorForm, Env.empty).whnf
      case _ => struct
    }
    constructed match {
      case Value.Applied(Head.Constant(name, _), arguments) => {
        environment.constructor(name).filter(_.inductive == structure).flatMap { constructor =>
          ConstructorArguments(constructor, arguments).field(field)
        }
      }
      case _ => None
    }
  }

  // ι: recursors and quotients

  /**
   * An application, reduced if its head is an eliminator whose major premise has just been supplied.
   * Reduction depends only on the major premise, so an application that does not reduce then never
   * does: later arguments are only appended.
   */
  private def reduceElimination(head: Head, arguments: Vector[Thunk]): Value = {
    val reduced = head match {
      case Head.Constant(name, levels) => eliminated(name, levels, arguments)
      case Head.Free(_) | Head.Projection(_, _, _) => None
    }
    reduced.getOrElse(Value.Applied(head, arguments))
  }

  /** The reduct of an application of the constant `name`, if it is an eliminator given its major premise last. */
  private def eliminated(name: Name, levels: List[Level], arguments: Vector[Thunk]): Option[Value] = {
    environment.recursor(name) match {
      case Some(recursor) if recursor.levelParams.length == levels.length => {
        val application = RecursorArguments(recursor, arguments)
        if application.isSaturated then reduceRecursor(application, levels) else None
      }
      case _ => {
        Quotient.eliminationOf(name).filter(_ => environment.isQuotientDeclared).flatMap { elimination =>
          if arguments.size == elimination.valuePosition + 1 then reduceQuotient(elimination, arguments) else None
        }
      }
    }
  }

  /** ι: the rule of the major premise's constructor, applied to the parameters, motives, minor premises and fields. */
  private def reduceRecursor(application: RecursorArguments[Thunk], levels: List[Level]): Option[Value] = {
    val recursor = application.recursor
    constructorForm(recursor, application.major) match {
      case Value.Applied(Head.Constant(constructor, _), constructed) => {
        for {
          rule <- recursor.ruleFor(constructor)
          fields <- rule.fieldsOf(constructed)
        } yield {
          val rhs = ruleInstances((recursor.name, levels, constructor)) {
            evaluate(rule.rhs, Env.at(LevelSubstitution.of(recursor.levelParams, levels)))
          }
          (application.beforeIndices ++ fields).foldLeft(rhs)(apply)
        }
      }
      case _ => None
    }
  }

  /** The major premise as a constructor application, as far as K, reduction, literals and η make it one. */
  private def constructorForm(recursor: ConstantInfo.Recursor, major: Thunk): Value = {
    val candidate = if recursor.isK then constructorForK(recursor, major) else major
    candidate.force.whnf match {
      case Value.Lit(literal: Literal.NatValue) => evaluate(literal.constructorForm, Env.empty)
      case Value.Lit(literal: Literal.StringValue) => evaluate(literal.constructorForm, Env.empty).whnf
      case reduced => expandStructure(recursor, reduced)
    }
  }

  /**
   * K-like reduction: for a recursor of a proposition with one constructor without fields, the major
   * premise is that constructor, applied to the parameters of the major's type, when their types are
   * equal.
   */
  private def constructorForK(recursor: ConstantInfo.Recursor, major: Thunk): Thunk = {
    val majorType = major.tpe.whnf
    val candidate = majorType match {
      case Value.Applied(Head.Constant(name, levels), arguments) if recursor.majorInductive.contains(name) => {
        environment.inductive(name).flatMap { inductive =>
          inductive.constructors.headOption.map { constructor =>
            Value.Applied(Head.Constant(constructor, levels), InductiveArguments(inductive, arguments).parameters)
          }
        }
      }
      case _ => None
    }
    candidate.filter(constructor => isDefEq(majorType, constructor.tpe)).map(Thunk.ready).getOrElse(major)
  }

  /**
   * Structure η on a major premise of a non-recursive structure type that is no constructor
   * application, when the recursor eliminates into every sort: `mk p⃗ (e.0) … (e.(n−1))`. For a
   * proposition this takes a proof apart: its fields are proofs, equal by proof irrelevance.
   */
  private def expandStructure(recursor: ConstantInfo.Recursor, major: Value): Value = {
    recursor.majorInductive match {
      case Some(inductive)
      if recursor.isLargeEliminating && environment.isStructureLike(inductive) && !isConstructorApplication(major) => {
        major.tpe.whnf match {
          case Value.Applied(Head.Constant(name, levels), typeArguments) if name == inductive => {
            etaExpanded(Thunk.ready(major), inductive, levels, typeArguments).getOrElse(major)
          }
          case _ => major
        }
      }
      case _ => major
    }
  }

  /** `mk p⃗ (major.0) … (major.(n−1))`, with the parameters of the major premise's type. */
  private def etaExpanded(
    major: Thunk,
    inductive: Name,
    levels: List[Level],
    typeArguments: Vector[Thunk]
  ): Option[Value] = {
    for {
      structure <- environment.inductive(inductive)
      constructorName <- structure.constructors.headOption
      constructor <- environment.constructor(constructorName)
    } yield {
      val fields = (0 until constructor.fieldCount).map(field => Thunk.ready(project(major, inductive, field)))
      Value.Applied(
        Head.Constant(constructorName, levels),
        InductiveArguments(structure, typeArguments).parameters ++ fields
      )
    }
  }

  private def isConstructorApplication(value: Value): Boolean = value match {
    case Value.Applied(Head.Constant(name, _), _) => environment.constructor(name).isDefined
    case _ => false
  }

  /*
   * Quot.lift f h (Quot.mk r a) ⇝ f a        Quot.ind h (Quot.mk r a) ⇝ h a
   */
  private def reduceQuotient(elimination: QuotientElimination, arguments: Vector[Thunk]): Option[Value] = {
    arguments(elimination.valuePosition).force.whnf match {
      case Value.Applied(Head.Constant(name, _), quotient)
      if name == KnownNames.quotMk && quotient.size == Quotient.constructorArity => {
        Some(apply(arguments(elimination.functionPosition).force, quotient.last))
      }
      case _ => None
    }
  }

  // Weak head normalization

  /** A stuck projection reduced through `whnf` of its structure, repeatedly; other values as they are. */
  @tailrec
  final def whnfCoreFull(value: Value): Value = value match {
    case Value.Applied(Head.Projection(structure, field, struct), arguments) => {
      projectConstructor(struct.force.whnf, structure, field) match {
        case Some(projected) => whnfCoreFull(arguments.foldLeft(projected.force)(apply))
        case None => value
      }
    }
    case _ => value
  }

  /**
   * The weak head normal form, which `Value.whnf` keeps: `whnfCoreFull`, then the `Nat` extension or
   * δ, repeated in a loop. Only the value asked for keeps its normal form; each value unfolded on the
   * way keeps its unfolding.
   */
  @tailrec
  final private[semantic] def computeWhnf(value: Value): Value = {
    val core = whnfCoreFull(value)
    reduceNat(core) match {
      case Some(literal) => literal
      case None => {
        core.unfolding match {
          case Some(unfolded) => computeWhnf(unfolded)
          case None => core
        }
      }
    }
  }

  /*
   * c.{ℓ⃗} a⃗ ⇝ v[u⃗ := ℓ⃗] a⃗    where c is a definition or theorem with parameters u⃗ and value v
   */
  /**
   * The δ-unfolding of a constant application, if its head unfolds at the levels it is given, which
   * `Value.unfolding` keeps.
   */
  private[semantic] def computeUnfolding(value: Value): Option[Value] = value match {
    case Value.Applied(Head.Constant(name, levels), arguments) => {
      environment.find(name).flatMap(_.unfolding).filter(_.levelParams.length == levels.length).map { unfolding =>
        val unfolded = instances((name, levels)) {
          evaluate(unfolding.value, Env.at(LevelSubstitution.of(unfolding.levelParams, levels)))
        }
        arguments.foldLeft(unfolded)(apply)
      }
    }
    case _ => None
  }

  // The Nat extension

  /** A `Nat` literal or `Nat.zero` as a natural number. */
  def natValue(value: Value): Option[Natural] = value match {
    case Value.Lit(Literal.NatValue(number)) => Some(number)
    case Value.Applied(Head.Constant(name, Nil), arguments) if name == KnownNames.natZero && arguments.isEmpty => {
      Some(Natural.zero)
    }
    case _ => None
  }

  /** Whether the value is `Nat.succ n` or a `NatOperation` on two arguments: what `reduceNat` may compute. */
  def isNatComputation(value: Value): Boolean = value match {
    case Value.Applied(Head.Constant(name, Nil), Vector(_)) => name == KnownNames.natSucc
    case Value.Applied(Head.Constant(name, Nil), Vector(_, _)) => NatOperation.named(name).isDefined
    case _ => false
  }

  /** `Nat.succ n` and the operations of `NatOperation` on arguments that reduce to literals. */
  def reduceNat(value: Value): Option[Value] = value match {
    case Value.Applied(Head.Constant(name, Nil), Vector(argument)) if name == KnownNames.natSucc => {
      natValue(argument.force.whnf).map(number => literalOrFail(NatOperation.literal(number.successor, config)))
    }
    case Value.Applied(Head.Constant(name, Nil), Vector(left, right)) => {
      for {
        operation <- NatOperation.named(name)
        leftNumber <- natValue(left.force.whnf)
        rightNumber <- natValue(right.force.whnf)
      } yield literalOrFail(operation.evaluate(leftNumber, rightNumber, config))
    }
    case _ => None
  }

  private def literalOrFail(result: Result[Expr, ResourceLimit]): Value = result match {
    case Result.Ok(term) => evaluate(term, Env.empty)
    case Result.Err(limit) => scope.fail(KernelError.ResourceLimitExceeded(limit))
  }
}
