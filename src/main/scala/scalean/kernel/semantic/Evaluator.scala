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
  Abstraction, BinderInfo, Code, Expr, KnownNames, Leaf, Level, LevelSubstitution, Literal, Local, LocalSupply, Name,
  Natural, Program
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

  /** The type of the term one level of which is `node`, which `Thunk.tpe` keeps. */
  private[kernel] def computeType(node: Node): Value

  /** The type of the term one level of which is `node`, verifying it, which `Thunk.checked` keeps. */
  private[kernel] def computeCheckedType(node: Node): Value

  /** Definitional equality of two well-typed values. */
  def isDefEq(left: Value, right: Value): Boolean
}

/**
 * Evaluation of programs into values, and weak head normalization of values, for one checking
 * session: an environment, the configuration, the locals of the declaration, and the session's
 * typing judgements. Every value and thunk it makes belongs to it (`Value.session`,
 * `Thunk.session`) and keeps what is computed from it here.
 *
 * A program is activated at universe levels into a root frame of its leaves; code in a frame is
 * delayed into a thunk, which knows one level of its term (`node`) and is evaluated from it. Sharing
 * is in the code: a shared subterm is one slot of one frame, so it is one thunk, evaluated at most
 * once, and making a thunk looks nothing up.
 *
 * Evaluation is `whnf_core` with cheap projections: β by entering a closure, ζ, ι on recursors and
 * quotients (with `whnf` of the major premise), and projections of constructor applications.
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
   * The constants at universe levels the session has met (`Instance`), by constant and levels. No
   * object of the environment stands for a constant at given levels, since a head is made at each
   * occurrence; without one owner, a constant's value would be evaluated again at each unfolding,
   * exponentially often along a chain of definitions that each use the one before twice.
   */
  private val instances = Memo[(Name, List[Level]), Instance]()

  /**
   * The weak head normal forms the session has computed, by the term of the value reduced. Equal
   * terms built at different places, by different code or by reduction, are different values, and
   * a value keeps its normal form only for itself; without one owner by term, a definition that uses
   * one argument twice would reduce it twice, exponentially often along a chain of such definitions.
   */
  private val normalForms = Memo[TermKey, Value]()

  /** The levels of a program checked as it is written: its universe parameters stay parameters. */
  private val asWritten = LevelSubstitution(Map.empty)

  def instance(constant: ConstantInfo, levels: List[Level]): Instance = {
    instances((constant.name, levels))(Instance(constant, levels))
  }

  // Programs

  /** The term of `program`, its universe parameters instantiated by `levels`, evaluated when forced. */
  def activate(program: Program, levels: LevelSubstitution): Thunk = {
    delay(program.body, Frame(program.leaves.map(leaf => Thunk.Suspended(Suspension.Instantiated(leaf, levels)))))
  }

  /** The term of `program` as it is written. */
  def activate(program: Program): Thunk = activate(program, asWritten)

  /** A closed term, compiled for this session alone. */
  def thunkOf(term: Expr): Thunk = activate(Program.of(term))

  /** `code` in `frame`, evaluated when forced: a slot's thunk, or a thunk of its own. */
  private[semantic] def delay(code: Code, frame: Frame): Thunk = code match {
    case Code.Slot(index) => frame(index)
    case _ => Thunk.Suspended(Suspension.Delayed(code, frame))
  }

  /** One level of the term `code` stands for in `frame`: its children are delayed in the frame. */
  @tailrec
  final private[semantic] def node(code: Code, frame: Frame): Node = code match {
    case Code.Slot(index) => frame(index).node
    case Code.Application(function, argument) => Node.Application(delay(function, frame), delay(argument, frame))
    case Code.Lambda(name, domain, body, info) => Node.Lambda(name, delay(domain, frame), close(body, frame), info)
    case Code.Pi(name, domain, body, info) => Node.Pi(name, delay(domain, frame), close(body, frame), info)
    case Code.Let(name, tpe, value, body) => Node.Let(name, delay(tpe, frame), delay(value, frame), close(body, frame))
    case Code.Projection(structure, field, struct) => Node.Projection(structure, field, delay(struct, frame))
    case Code.Share(value, body) => node(body, frame.bind(delay(value, frame)))
  }

  /** An abstraction closed in `frame`: its captures delayed there. */
  private def close(abstraction: Abstraction, frame: Frame): Closure = {
    Closure(abstraction, abstraction.captures.map(delay(_, frame)))
  }

  /** A leaf of a program at universe levels. */
  private[semantic] def leafNode(leaf: Leaf, levels: LevelSubstitution): Node = leaf match {
    case Leaf.Sort(level) => Node.Sort(level.instantiate(levels))
    case Leaf.Constant(name, constantLevels) => Node.Constant(name, constantLevels.map(_.instantiate(levels)))
    case Leaf.Lit(literal) => Node.Lit(literal)
    case Leaf.Free(local) => Node.Free(variableOf(local))
  }

  /** The value of `code` in `frame`: a slot's thunk forced, or the code's node evaluated. */
  @tailrec
  final private[semantic] def valueOf(code: Code, frame: Frame): Value = code match {
    case Code.Slot(index) => frame(index).force
    case Code.Share(value, body) => valueOf(body, frame.bind(delay(value, frame)))
    case _ => evaluate(node(code, frame))
  }

  // Evaluation

  /** The value of the term one level of which is `node`, which `Thunk.force` keeps. */
  private[semantic] def evaluate(node: Node): Value = node match {
    case Node.Sort(level) => Value.Sort(level)
    case Node.Constant(name, levels) => Value.Applied(Head.Constant(name, levels), Vector.empty)
    case Node.Lit(literal) => Value.Lit(literal)
    case Node.Free(variable) => {
      variable.definition.fold(Value.Applied(Head.Free(variable), Vector.empty))(_.force)
    }
    case Node.Application(function, argument) => apply(function.force, argument)
    case Node.Lambda(name, domain, body, info) => Value.Lambda(name, domain, body, info)
    case Node.Pi(name, domain, body, info) => Value.Pi(name, domain, body, info)
    case Node.Let(_, _, value, body) => body.instance(value)
    case Node.Projection(structure, field, struct) => project(struct, structure, field)
  }

  // Variables

  /**
   * The variable of a local met as a leaf: its type and definition are the local's own, compiled
   * once with the local and activated here.
   */
  private[semantic] def variableOf(local: Local): Variable = {
    Variable(local, activate(local.typeProgram), local.valueProgram.map(activate))
  }

  /**
   * A variable for a binder opened by inference or conversion: a fresh local of the declaration,
   * whose syntactic type, the term `tpe` stands for, is built only if it is asked for.
   */
  def freshVariable(name: Name, tpe: Thunk, info: BinderInfo): Variable = {
    Variable(locals.fresh(name, tpe.term, info), tpe, None)
  }

  /**
   * A variable for a `let` opened by inference: a fresh `let`-bound local of the declaration, whose
   * type and value are built likewise.
   */
  def definedVariable(name: Name, tpe: Thunk, definition: Thunk): Variable = {
    Variable(locals.freshLet(name, tpe.term, definition.term), tpe, Some(definition))
  }

  /*
   * (fun x => b) a ⇝ b[x := a]                 β
   * rec p⃗ m⃗ c⃗ i⃗ (k q⃗ f⃗) ⇝ rhs p⃗ m⃗ c⃗ f⃗        ι, once the major premise is supplied
   */
  def apply(function: Value, argument: Thunk): Value = function match {
    case Value.Lambda(_, _, body, _) => body.instance(argument)
    case Value.Applied(head, arguments) => reduceElimination(head, arguments :+ argument)
    case Value.Sort(_) | Value.Pi(_, _, _, _) | Value.Lit(_) => {
      throw IllegalStateException(s"$function is applied to an argument")
    }
  }

  /*
   * (mk p⃗ f₀ … fₙ₋₁).j ⇝ fⱼ    where mk is a constructor of the projected structure
   */
  /** The projection of a structure, reduced when the structure is a constructor application without δ. */
  private def project(struct: Thunk, structure: Name, field: Int): Value = {
    projectConstructor(struct.force, structure, field) match {
      case Some(value) => value.force
      case None => Value.Applied(Head.Projection(structure, field, struct), Vector.empty)
    }
  }

  /** `struct.field` as a thunk, projected when forced. */
  def delayProjection(struct: Thunk, structure: Name, field: Int): Thunk = {
    Thunk.Suspended(Suspension.Given(Node.Projection(structure, field, struct)))
  }

  /**
   * The constructor form of a literal (`Literal.constructorForm`), compiled and evaluated where it is
   * needed. The literal does not keep it: the form of `n + 1` holds `n`, so a literal counted down
   * would keep every literal below it.
   */
  def constructorForm(literal: Literal): Value = thunkOf(literal.constructorForm).force

  /** The field of a constructor application of `structure`; a string literal counts as its constructor form. */
  def projectConstructor(struct: Value, structure: Name, field: Int): Option[Thunk] = {
    val constructed = struct match {
      case Value.Lit(literal: Literal.StringValue) => constructorForm(literal).whnf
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
    asConstructorApplication(recursor, application.major) match {
      case Value.Applied(Head.Constant(constructor, _), constructed) => {
        for {
          rule <- recursor.ruleFor(constructor)
          fields <- rule.fieldsOf(constructed)
          rhs <- instance(recursor, levels).rule(constructor)
        } yield (application.beforeIndices ++ fields).foldLeft(rhs)(apply)
      }
      case _ => None
    }
  }

  /** The major premise as a constructor application, as far as K, reduction, literals and η make it one. */
  private def asConstructorApplication(recursor: ConstantInfo.Recursor, major: Thunk): Value = {
    val candidate = if recursor.isK then constructorForK(recursor, major) else major
    candidate.force.whnf match {
      case Value.Lit(literal: Literal.NatValue) => constructorForm(literal)
      case Value.Lit(literal: Literal.StringValue) => constructorForm(literal).whnf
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
   * δ, repeated in a loop. A core that takes neither step is its own normal form. Any other core has
   * its normal form remembered by its term (`normalForms`), so that equal terms reduce once wherever
   * they are built; each value unfolded on the way keeps only its unfolding.
   */
  private[semantic] def computeWhnf(value: Value): Value = {
    val core = whnfCoreFull(value)
    if isNatComputation(core) || unfoldsByDelta(core) then normalForms(TermKey(core))(normalize(core)) else core
  }

  /** The normal form of a core: the `Nat` extension or δ, then `whnfCoreFull`, repeatedly. */
  @tailrec
  private def normalize(core: Value): Value = {
    reduceNat(core) match {
      case Some(literal) => literal
      case None => {
        core.unfolding match {
          case Some(unfolded) => normalize(whnfCoreFull(unfolded))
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
      unfoldable(name, levels).flatMap { constant =>
        instance(constant, levels).value.map(unfolded => arguments.foldLeft(unfolded)(apply))
      }
    }
    case _ => None
  }

  /** Whether the value is a constant application that δ unfolds, without unfolding it. */
  private def unfoldsByDelta(value: Value): Boolean = value match {
    case Value.Applied(Head.Constant(name, levels), _) => unfoldable(name, levels).isDefined
    case _ => false
  }

  /** The constant `name`, if it is a definition or theorem that unfolds at `levels`. */
  private[kernel] def unfoldable(name: Name, levels: List[Level]): Option[ConstantInfo] = {
    environment.find(name).filter(_.unfolding.exists(_.levelParams.length == levels.length))
  }

  // The Nat extension

  /** A `Nat` literal or `Nat.zero` as a natural number. */
  def natValue(value: Value): Option[Natural] = value match {
    case Value.Lit(Literal.NatValue(number)) => Some(number)
    case Value.Applied(Head.Constant(name, Nil), Vector()) if name == KnownNames.natZero => Some(Natural.zero)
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

  private def literalOrFail(result: Result[Leaf, ResourceLimit]): Value = result match {
    case Result.Ok(leaf) => evaluate(leafNode(leaf, asWritten))
    case Result.Err(limit) => scope.fail(KernelError.ResourceLimitExceeded(limit))
  }
}
