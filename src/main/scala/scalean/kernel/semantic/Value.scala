package scalean.kernel.semantic

import scalean.kernel.term.{BinderInfo, Expr, Level, LevelSubstitution, Literal, Local, Name, StructuralHash}

/**
 * A term in weak head normal form without δ-unfolding: what the reference's `whnf_core` computes
 * with cheap projections. Its parts that are not yet needed stay suspended as thunks and closures.
 *
 * A value belongs to the session that made it (`session`), outside its pattern fields: its
 * constants mean what they mean in that session's environment, which never changes. Its weak head
 * normal form, δ-unfolding and type are therefore properties of the value, and each is computed at
 * most once, when first asked for.
 */
enum Value {

  /** The session that made the value. */
  def session: Evaluator

  /** A sort, its level instantiated. */
  case Sort(level: Level)(using val session: Evaluator)

  case Pi(name: Name, domain: Thunk, codomain: Closure, info: BinderInfo)(using val session: Evaluator)

  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)(using val session: Evaluator)

  case Lit(literal: Literal)(using val session: Evaluator)

  /**
   * A head applied to arguments, none or more. It is neutral when the head is a variable, a stuck
   * projection, or a constant whose reduction is stuck (an axiom or opaque constant, an inductive
   * type, an eliminator on a neutral major premise); canonical when the head is a constructor; and
   * glued when the head is a definition or theorem, whose unfolding is computed only on demand.
   */
  case Applied(head: Head, arguments: Vector[Thunk])(using val session: Evaluator)

  /** The weak head normal form: `whnfCoreFull`, then the `Nat` extension or δ, repeatedly. */
  lazy val whnf: Value = session.computeWhnf(this)

  /** The δ-unfolding of a constant application whose head unfolds at the levels it is given. */
  lazy val unfolding: Option[Value] = session.computeUnfolding(this)

  /** The type of the term this value stands for, as the reference's `infer_type` gives it. */
  lazy val tpe: Value = session.computeType(this)

  /**
   * Whether the term this value stands for has free variables, as the reference's `has_fvar` finds
   * on it: a variable at the head, or free variables in a part, each judged by its origin.
   */
  def hasFreeVariables: Boolean = this match {
    case Sort(_) | Lit(_) => false
    case Pi(_, domain, codomain, _) => domain.hasFreeVariables || codomain.hasFreeVariables
    case Lambda(_, domain, body, _) => domain.hasFreeVariables || body.hasFreeVariables
    case Applied(head, arguments) => head.hasFreeVariables || arguments.exists(_.hasFreeVariables)
  }

  /**
   * The structural hash of the term this value stands for, as `Expr.structuralHash` gives it to
   * that term: a property of the value's parts, which never change, computed at most once.
   */
  lazy val structuralHash: Long = this match {
    case Sort(level) => StructuralHash.sort(level)
    case Lit(literal) => StructuralHash.literal(literal)
    case Pi(_, domain, codomain, _) => StructuralHash.pi(domain.structuralHash, codomain.structuralHash)
    case Lambda(_, domain, body, _) => StructuralHash.lambda(domain.structuralHash, body.structuralHash)
    case Applied(head, arguments) => {
      arguments.foldLeft(head.structuralHash)((function, argument) =>
        StructuralHash.application(function, argument.structuralHash)
      )
    }
  }

  /**
   * The term this value stands for (`Readback`): a property of the value's parts, which never
   * change, computed at most once.
   */
  lazy val term: Expr = Readback.termOf(this)

  override def toString: String = term.toString
}

/** The head of an applied value, as the reference's terms have them. */
enum Head {

  /** A variable of the checking context. */
  case Free(variable: Variable)

  /** A constant, its levels instantiated. */
  case Constant(name: Name, levels: List[Level])

  /**
   * A projection of a structure that does not reduce to a constructor application of `structure`
   * without δ-unfolding. The structure stays a thunk, so that readback shows the term the reference
   * would keep.
   */
  case Projection(structure: Name, field: Int, struct: Thunk)

  def hasFreeVariables: Boolean = this match {
    case Free(_) => true
    case Constant(_, _) => false
    case Projection(_, _, struct) => struct.hasFreeVariables
  }

  def structuralHash: Long = this match {
    case Free(variable) => StructuralHash.freeVariable(variable.local)
    case Constant(name, levels) => StructuralHash.constant(name, levels)
    case Projection(structure, field, struct) => StructuralHash.projection(structure, field, struct.structuralHash)
  }
}

/**
 * A local of the checking context as a value: its type and, for a `let`, its definition, both
 * evaluated on demand. Variables are equal iff their locals are.
 */
final class Variable private[semantic] (val local: Local, val tpe: Thunk, val definition: Option[Thunk]) {
  override def equals(other: Any): Boolean = other match {
    case that: Variable => local == that.local
    case _ => false
  }

  override def hashCode: Int = local.hashCode
}

/**
 * An environment of evaluation: the instantiation of universe parameters, and the entries of the
 * bound variables, the entry of `#0` last. Extending it costs constant time, and so does looking an
 * index up.
 */
final class Env private (val levels: LevelSubstitution, entries: Vector[Entry]) {
  def size: Int = entries.size

  /** The entry of the bound variable `#index`. */
  def entry(index: Int): Entry = {
    entries.lift(entries.size - 1 - index).getOrElse(throw IllegalStateException(s"#$index is not bound"))
  }

  def :+(entry: Entry): Env = new Env(levels, entries :+ entry)

  /**
   * Whether `term`, with this environment substituted for its loose bound variables beyond its
   * first `binders`, has free variables: a free variable of its own, or an occurrence of a bound
   * variable whose entry has free variables.
   */
  def hasFreeVariablesIn(term: Expr, binders: Int): Boolean = {
    term.hasFreeVariables || term.looseBVars.exists { index =>
      index >= binders && entry(index - binders).value.hasFreeVariables
    }
  }

  /**
   * The structural hash of `term` with this environment substituted for its loose bound variables
   * beyond its first `binders`: the hash of the instantiated term, found without building it.
   */
  def structuralHashOf(term: Expr, binders: Int): Long = InstantiationHashes(this).of(term, binders)
}

object Env {

  /** The environment of a closed term whose universe parameters are instantiated by `levels`. */
  def at(levels: LevelSubstitution): Env = new Env(levels, Vector.empty)

  val empty: Env = at(LevelSubstitution(Map.empty))
}

/** The binding of a bound variable. */
enum Entry {
  def value: Thunk

  /** A binding made by β or ζ: the variable stands for the value, whose type is its own. */
  case Untyped(value: Thunk)

  /** A binding made by checking: the variable stands for the value at its declared type. */
  case Typed(value: Thunk, tpe: Thunk)
}

/** A body under one binder, evaluated when the binder is instantiated. */
enum Closure {

  /** The body of a λ or Π, in the environment it was evaluated in. */
  case Body(env: Env, term: Expr)

  /** Whether the body has free variables other than its binder's. */
  def hasFreeVariables: Boolean = this match {
    case Body(env, term) => env.hasFreeVariablesIn(term, 1)
  }

  /**
   * The structural hash of the body, under its binder: a property of the environment and the term,
   * which never change, computed at most once.
   */
  lazy val structuralHash: Long = this match {
    case Body(env, term) => env.structuralHashOf(term, 1)
  }
}

object Closure {

  /** The body of `fun x => function x`, the η-expansion of `function`, under its binder. */
  def etaOf(function: Thunk): Closure = Body(Env.empty :+ Entry.Untyped(function), appliedToBinder)

  /** `#1 #0`: a function bound outside the binder, applied to the binder. */
  private val appliedToBinder = Expr.App(Expr.BVar(1), Expr.BVar(0))
}

/**
 * A value, or what it is computed from, made by one session (`session`). Forcing is call-by-need:
 * the value is computed once, when first asked for. The origin stays available, so that readback
 * and comparisons can use the term a thunk stands for without forcing it. Its value and its types
 * are properties of the origin in the session's environment, and each is computed at most once.
 */
final class Thunk private (val origin: Origin, val session: Evaluator) {
  lazy val force: Value = origin match {
    case Origin.Delayed(env, term) => session.computeValue(term, env)
    case Origin.Ready(value) => value
    case Origin.Defined(_, definition) => definition.force
  }

  /** The type of the term the thunk stands for, found without forcing it. */
  lazy val tpe: Value = session.computeType(origin)

  /** The type of the term the thunk stands for, once inference has verified that the term is well typed. */
  lazy val checked: Value = session.computeCheckedType(origin)

  /**
   * Whether the term the thunk stands for has free variables, judged by its origin without forcing
   * it: a `let`-bound variable counts as free, as the reference's `let` variables do. It is a
   * property of the origin, which never changes, and so is computed at most once.
   */
  lazy val hasFreeVariables: Boolean = origin.hasFreeVariables

  /**
   * The structural hash of the term the thunk stands for, found from its origin without forcing it.
   * It is a property of the origin, and so is computed at most once.
   */
  lazy val structuralHash: Long = origin.structuralHash

  /**
   * The term the thunk stands for (`Readback`), read back from its origin without forcing it. It is
   * a property of the origin, and so is computed at most once.
   */
  lazy val term: Expr = Readback.termOf(origin)

  override def toString: String = term.toString
}

object Thunk {

  /** A value that needs no computation, in the session of the value. */
  def ready(value: Value): Thunk = new Thunk(Origin.Ready(value), value.session)

  /** A term in an environment, evaluated by `session` when forced. */
  private[semantic] def delayed(term: Expr, env: Env)(using session: Evaluator): Thunk = {
    new Thunk(Origin.Delayed(env, term), session)
  }

  /** A `let`-bound variable: forcing it is ζ-reduction to its definition. */
  private[semantic] def defined(variable: Variable, definition: Thunk): Thunk = {
    new Thunk(Origin.Defined(variable, definition), definition.session)
  }
}

/** What a thunk stands for. */
enum Origin {

  /** A term to evaluate in an environment. */
  case Delayed(env: Env, term: Expr)

  /** A value that needed no computation. */
  case Ready(value: Value)

  /**
   * A `let`-bound variable of the checking context, with its definition: it counts as a variable,
   * and forcing it is ζ.
   */
  case Defined(variable: Variable, definition: Thunk)

  def hasFreeVariables: Boolean = this match {
    case Delayed(env, term) => env.hasFreeVariablesIn(term, 0)
    case Ready(value) => value.hasFreeVariables
    case Defined(_, _) => true
  }

  def structuralHash: Long = this match {
    case Delayed(env, term) => env.structuralHashOf(term, 0)
    case Ready(value) => value.structuralHash
    case Defined(variable, _) => StructuralHash.freeVariable(variable.local)
  }
}
