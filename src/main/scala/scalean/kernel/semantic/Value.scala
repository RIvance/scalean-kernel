package scalean.kernel.semantic

import scalean.kernel.term.{BinderInfo, Expr, Level, LevelSubstitution, Literal, Local, Name}

/**
 * A term in weak head normal form without δ-unfolding: what the reference's `whnf_core` computes
 * with cheap projections. Values belong to the evaluator that made them; their parts that are not
 * yet needed stay suspended as thunks and closures.
 */
enum Value {

  /** A sort, its level instantiated. */
  case Sort(level: Level)

  case Pi(name: Name, domain: Thunk, codomain: Closure, info: BinderInfo)

  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)

  case Lit(literal: Literal)

  /**
   * A head applied to arguments, none or more. It is neutral when the head is a variable, a stuck
   * projection, or a constant whose reduction is stuck (an axiom or opaque constant, an inductive
   * type, an eliminator on a neutral major premise); canonical when the head is a constructor; and
   * glued when the head is a definition or theorem, whose unfolding is computed only on demand.
   */
  case Applied(head: Head, arguments: Vector[Thunk])

  override def toString: String = Readback.readback(this).toString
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
}

/**
 * A local of the checking context as a value: its type and, for a `let`, its definition, both
 * evaluated on demand. Variables are equal iff their locals are; one evaluator makes one variable
 * per local.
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
}

/**
 * A value, or what it is computed from. Forcing is call-by-need: the value is computed once, when
 * first asked for. The origin stays available, so that readback and comparisons can use the term
 * a thunk stands for without forcing it.
 */
final class Thunk private (val origin: Origin, compute: () => Value) {
  lazy val force: Value = compute()

  override def toString: String = Readback.readback(this).toString
}

object Thunk {

  /** A value that needs no computation. */
  def ready(value: Value): Thunk = new Thunk(Origin.Ready(value), () => value)

  /** A term in an environment, evaluated by `evaluate` when forced. */
  private[semantic] def delayed(term: Expr, env: Env)(evaluate: => Value): Thunk = {
    new Thunk(Origin.Delayed(env, term), () => evaluate)
  }

  /** A `let`-bound variable: forcing it is ζ-reduction to its definition. */
  private[semantic] def defined(variable: Variable, definition: Thunk): Thunk = {
    new Thunk(Origin.Defined(variable), () => definition.force)
  }
}

/** What a thunk stands for. */
enum Origin {

  /** A term to evaluate in an environment. */
  case Delayed(env: Env, term: Expr)

  /** A value that needed no computation. */
  case Ready(value: Value)

  /** A `let`-bound variable of the checking context: it counts as a variable, and forcing it is ζ. */
  case Defined(variable: Variable)
}
