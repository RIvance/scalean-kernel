package scalean.kernel.typing

import scalean.kernel.contract.{KernelError, ProjectionError}
import scalean.kernel.environment.{ConstantInfo, InductiveArguments}
import scalean.kernel.semantic.{Closure, Head, Thunk, Value, Variable}
import scalean.kernel.term.{Expr, Level, Name}

/**
 * The types of values, for a `Session`: the type the reference's `infer_type` gives the term a
 * value stands for, which the value keeps (`Value.tpe`). A thunk's type is inferred from its node,
 * without forcing it (`Thunk.tpe`, `Inference`).
 */
trait ValueTyping { self: Session =>

  /*
   * typeOf(Sort ℓ) = Sort (succ ℓ)              typeOf((x : A) → B) = Sort (imax ℓ₁ ℓ₂)
   * typeOf(fun x : A => b) = (x : A) → B        typeOf(h a⃗) = the type of h instantiated by a⃗
   */
  private[kernel] def computeType(value: Value): Value = value match {
    case Value.Sort(level) => Value.Sort(level.succ)
    case Value.Lit(literal) => Value.Applied(Head.Constant(literal.typeName, Nil), Vector.empty)
    case Value.Pi(name, domain, codomain, info) => {
      val variable = freshVariable(name, domain, info)
      val bodyLevel = sortOf(codomain.instance(variable.thunk)).level
      Value.Sort(Level.imax(ensureSort(domain.tpe).level, bodyLevel))
    }
    case Value.Lambda(name, domain, body, info) => {
      val variable = freshVariable(name, domain, info)
      piOver(Vector(variable), body.delayInstance(variable.thunk).tpe)
    }
    case Value.Applied(head, arguments) => {
      arguments.foldLeft(typeOfHead(head)) { (functionType, argument) =>
        ensurePi(functionType).codomain.instance(argument)
      }
    }
  }

  private def typeOfHead(head: Head): Value = head match {
    case Head.Free(variable) => variable.tpe.force
    case Head.Constant(name, levels) => {
      constantType(environment.find(name).getOrElse(fail(KernelError.UnknownConstant(name))), levels)
    }
    case Head.Projection(structure, field, struct) => {
      projectionType(struct, struct.tpe, structure, field)(Expr.Projection(structure, field, struct.term))
    }
  }

  /** The type of a constant at `levels`, one for each of its universe parameters. */
  def constantType(constant: ConstantInfo, levels: List[Level]): Value = instance(constant, levels).tpe

  /** The sort of a value that is a type. */
  def sortOf(tpe: Value): Value.Sort = ensureSort(tpe.tpe)

  /** Whether a type is a proposition: its sort is always `Prop`. */
  def isProposition(tpe: Value): Boolean = sortOf(tpe).level.isAlwaysZero

  /** The value, or else its weak head normal form, as a sort; `SortExpected` otherwise. */
  def ensureSort(value: Value): Value.Sort = value match {
    case sort: Value.Sort => sort
    case _ => {
      value.whnf match {
        case sort: Value.Sort => sort
        case _ => fail(KernelError.SortExpected(value.term))
      }
    }
  }

  /** The value, or else its weak head normal form, as a Π; `FunctionExpected` otherwise. */
  def ensurePi(value: Value): Value.Pi = value match {
    case pi: Value.Pi => pi
    case _ => {
      value.whnf match {
        case pi: Value.Pi => pi
        case _ => fail(KernelError.FunctionExpected(value.term))
      }
    }
  }

  /**
   * The Π type over `variables`, one or more, of `body`, a type that mentions them: the reference's
   * `mk_pi`, by reading the body back, abstracting the variables' locals and compiling the result.
   * The first domain stays the first variable's own thunk.
   */
  def piOver(variables: Vector[Variable], body: Value): Value = {
    thunkOf(Expr.pis(variables.map(_.local), body.term)).force match {
      case Value.Pi(name, _, codomain, info) => Value.Pi(name, variables.head.tpe, codomain, info)
      case other => other
    }
  }

  /*
   * e : S p⃗ i⃗    S has one constructor mk : (p⃗ : P⃗) → (f₀ : F₀) → … → S p⃗ i⃗    j < n
   * ─────────────────────────────────────────────────────────────────────────────── Proj
   * e.j : Fⱼ[p⃗, e.0, …, e.(j−1)]
   *
   * When `S p⃗ i⃗` is a proposition, the projected field and every earlier field a later field
   * depends on must be propositions: no data is taken out of a proof.
   */
  /** The type of `struct.fieldIndex` for a structure of type `structType`; `projection` names it in errors. */
  def projectionType(struct: Thunk, structType: Value, structureName: Name, fieldIndex: Int)(
    projection: => Expr
  ): Value = {
    def invalid(reason: ProjectionError): Nothing = fail(KernelError.InvalidProjection(projection, reason))
    val structureType = structType.whnf
    def notAStructure: Nothing = invalid(ProjectionError.NotAStructure(structureType.term))
    val (structure, levels, arguments) = structureType match {
      case Value.Applied(Head.Constant(name, levels), arguments) => (name, levels, arguments)
      case _ => notAStructure
    }
    if structure != structureName then invalid(ProjectionError.StructureMismatch(structureName, structure))
    val inductive = environment.inductive(structure).getOrElse(notAStructure)
    val application = InductiveArguments(inductive, arguments)
    val constructorName = inductive.constructors match {
      case List(single) if application.isComplete => single
      case _ => notAStructure
    }
    val constructor = environment.find(constructorName).getOrElse(fail(KernelError.UnknownConstant(constructorName)))
    def domainAndCodomain(tpe: Value): (Thunk, Closure) = tpe.whnf match {
      case Value.Pi(_, domain, codomain, _) => (domain, codomain)
      case _ => invalid(ProjectionError.FieldIndexOutOfRange(fieldIndex))
    }
    val afterParameters = application.parameters.foldLeft(constantType(constructor, levels)) {
      (tpe, parameter) =>
        tpe.whnf match {
          case Value.Pi(_, _, codomain, _) => codomain.instance(parameter)
          case _ => invalid(ProjectionError.IllFormedConstructor(constructorName))
        }
    }
    val inProposition = isProposition(structureType)
    val fieldType = (0 until fieldIndex).foldLeft(afterParameters) { (tpe, earlier) =>
      val (domain, codomain) = domainAndCodomain(tpe)
      if codomain.mentionsArgument && inProposition && !isProposition(domain.force) then {
        invalid(ProjectionError.DataFromProposition(earlier))
      }
      codomain.instance(delayProjection(struct, structure, earlier))
    }
    val (domain, _) = domainAndCodomain(fieldType)
    if inProposition && !isProposition(domain.force) then invalid(ProjectionError.DataFromProposition(fieldIndex))
    domain.force
  }
}
