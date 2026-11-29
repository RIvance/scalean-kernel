package scalean.kernel.typing

import scalean.kernel.contract.{KernelError, ProjectionError}
import scalean.kernel.environment.ConstantInfo
import scalean.kernel.semantic.{Closure, Entry, Env, Head, Origin, Readback, Thunk, Value, Variable}
import scalean.kernel.term.{Expr, Level, LevelSubstitution, Name}
import scalean.util.{IdentityKey, Memo}

/**
 * The types of values, for a `Session`: the type the reference's `infer_type` gives the term a
 * value stands for. A thunk's type is found from its origin, without forcing it.
 */
trait ValueTyping { self: Session =>

  /**
   * The types of constants at given levels, by constant and levels, and the types of values, by
   * value. Both depend only on these and on the session's environment; values are immutable.
   */
  private val constantTypes = Memo[(Name, List[Level]), Value]()
  private val valueTypes = Memo[IdentityKey[Value], Value]()

  /** The type of a well-typed thunk, without forcing it. */
  def typeOf(value: Thunk): Value = value.origin match {
    case Origin.Delayed(env, term) => inferType(term, env)
    case Origin.Ready(ready) => typeOfValue(ready)
    case Origin.Defined(variable) => variable.tpe.force
  }

  /*
   * typeOf(Sort ℓ) = Sort (succ ℓ)              typeOf((x : A) → B) = Sort (imax ℓ₁ ℓ₂)
   * typeOf(fun x : A => b) = (x : A) → B        typeOf(h a⃗) = the type of h instantiated by a⃗
   */
  /** The type of a well-typed value. */
  def typeOfValue(value: Value): Value = valueTypes(IdentityKey(value)) {
    value match {
      case Value.Sort(level) => Value.Sort(level.succ)
      case Value.Lit(literal) => Value.Applied(Head.Constant(literal.typeName, Nil), Vector.empty)
      case Value.Pi(name, domain, codomain, info) => {
        val variable = freshVariable(name, domain, info)
        val bodyLevel = sortOf(instance(codomain, reference(variable.local))).level
        Value.Sort(Level.imax(ensureSort(typeOf(domain)).level, bodyLevel))
      }
      case Value.Lambda(name, domain, Closure.Body(env, body), info) => {
        val variable = freshVariable(name, domain, info)
        piOver(Vector(variable), inferType(body, env :+ Entry.Typed(reference(variable.local), domain)))
      }
      case Value.Applied(head, arguments) => {
        arguments.foldLeft(typeOfHead(head)) { (functionType, argument) =>
          instance(ensurePi(functionType).codomain, argument)
        }
      }
    }
  }

  private def typeOfHead(head: Head): Value = head match {
    case Head.Free(variable) => variable.tpe.force
    case Head.Constant(name, levels) => {
      constantType(environment.find(name).getOrElse(fail(KernelError.UnknownConstant(name))), levels)
    }
    case Head.Projection(structure, field, struct) => {
      projectionType(
        struct,
        typeOf(struct),
        structure,
        field
      )(Expr.Projection(structure, field, Readback.readback(struct)))
    }
  }

  /** The type of a constant at `levels`, one for each of its universe parameters. */
  def constantType(constant: ConstantInfo, levels: List[Level]): Value = constantTypes((constant.name, levels)) {
    evaluate(constant.tpe, Env.at(LevelSubstitution.of(constant.levelParams, levels)))
  }

  /** The sort of a value that is a type. */
  def sortOf(tpe: Value): Value.Sort = ensureSort(typeOfValue(tpe))

  /** Whether a type is a proposition: its sort is always `Prop`. */
  def isProposition(tpe: Value): Boolean = sortOf(tpe).level.isAlwaysZero

  /** The value, or else its weak head normal form, as a sort; `SortExpected` otherwise. */
  def ensureSort(value: Value): Value.Sort = value match {
    case sort: Value.Sort => sort
    case _ => {
      whnf(value) match {
        case sort: Value.Sort => sort
        case _ => fail(KernelError.SortExpected(Readback.readback(value)))
      }
    }
  }

  /** The value, or else its weak head normal form, as a Π; `FunctionExpected` otherwise. */
  def ensurePi(value: Value): Value.Pi = value match {
    case pi: Value.Pi => pi
    case _ => {
      whnf(value) match {
        case pi: Value.Pi => pi
        case _ => fail(KernelError.FunctionExpected(Readback.readback(value)))
      }
    }
  }

  /**
   * The Π type over `variables` of `body`, a type that mentions them: the reference's `mk_pi`, by
   * reading the body back and abstracting the variables' locals. The first domain stays the
   * variable's own thunk.
   */
  def piOver(variables: Vector[Variable], body: Value): Value = {
    Expr.pis(variables.map(_.local), Readback.readback(body)) match {
      case Expr.Pi(name, _, codomain, info) => {
        Value.Pi(name, variables.head.tpe, Closure.Body(Env.empty, codomain), info)
      }
      case closed => evaluate(closed, Env.empty)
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
    val structureType = whnf(structType)
    def notAStructure: Nothing = invalid(ProjectionError.NotAStructure(Readback.readback(structureType)))
    val (structure, levels, arguments) = structureType match {
      case Value.Applied(Head.Constant(name, levels), arguments) => (name, levels, arguments)
      case _ => notAStructure
    }
    if structure != structureName then invalid(ProjectionError.StructureMismatch(structureName, structure))
    val inductive = environment.inductive(structure).getOrElse(notAStructure)
    val constructorName = inductive.constructors match {
      case List(single) if arguments.size == inductive.parameterCount + inductive.indexCount => single
      case _ => notAStructure
    }
    val constructor = environment.find(constructorName).getOrElse(fail(KernelError.UnknownConstant(constructorName)))
    def domainAndCodomain(tpe: Value): (Thunk, Closure) = whnf(tpe) match {
      case Value.Pi(_, domain, codomain, _) => (domain, codomain)
      case _ => invalid(ProjectionError.FieldIndexOutOfRange(fieldIndex))
    }
    val afterParameters = arguments.take(inductive.parameterCount).foldLeft(constantType(constructor, levels)) {
      (tpe, parameter) =>
        whnf(tpe) match {
          case Value.Pi(_, _, codomain, _) => instance(codomain, parameter)
          case _ => invalid(ProjectionError.IllFormedConstructor(constructorName))
        }
    }
    val inProposition = isProposition(structureType)
    val fieldType = (0 until fieldIndex).foldLeft(afterParameters) { (tpe, earlier) =>
      val (domain, codomain) = domainAndCodomain(tpe)
      if dependsOnBinder(codomain) && inProposition && !isProposition(domain.force) then {
        invalid(ProjectionError.DataFromProposition(earlier))
      }
      instance(codomain, projectionOf(struct, structure, earlier))
    }
    val (domain, _) = domainAndCodomain(fieldType)
    if inProposition && !isProposition(domain.force) then invalid(ProjectionError.DataFromProposition(fieldIndex))
    domain.force
  }

  private def dependsOnBinder(closure: Closure): Boolean = closure match {
    case Closure.Body(_, term) => term.hasLooseBVar(0)
  }

  /** `struct.field` as a thunk, projected when forced. */
  private def projectionOf(struct: Thunk, structure: Name, field: Int): Thunk = {
    delay(Expr.Projection(structure, field, Expr.BVar(0)), Env.empty :+ Entry.Untyped(struct))
  }
}
