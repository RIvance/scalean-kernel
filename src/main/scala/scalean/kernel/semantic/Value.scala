package scalean.kernel.semantic

import scalean.kernel.term.{BinderInfo, Expr, Level, Literal, Local, Name, StructuralHash}

/**
 * A term in weak head normal form without δ-unfolding: what the reference's `whnf_core` computes
 * with cheap projections. Its parts that are not yet needed stay suspended as thunks and closures.
 *
 * A value belongs to the session that made it (`session`), outside its pattern fields: its
 * constants mean what they mean in that session's environment, which never changes. Its weak head
 * normal form, δ-unfolding and type are therefore properties of the value, and each is computed at
 * most once, when first asked for; so are its hash, its newest free variable and its term, from
 * those of its parts.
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
   * One level of the term the value stands for. A spine is read as nested binary applications, as
   * `Expr` has them: its last argument applied to the value of the spine without it.
   */
  def node: Node = this match {
    case Sort(level) => Node.Sort(level)
    case Lit(literal) => Node.Lit(literal)
    case Pi(name, domain, codomain, info) => Node.Pi(name, domain, codomain, info)
    case Lambda(name, domain, body, info) => Node.Lambda(name, domain, body, info)
    case Applied(head, arguments) => {
      arguments.lastOption match {
        case Some(last) => Node.Application(Thunk.ready(Applied(head, arguments.init)(using session)), last)
        case None => head.node
      }
    }
  }

  /** The structural hash of the term, as its node gives it, without building the nodes of a spine. */
  lazy val hash: Long = this match {
    case Applied(head, arguments) => {
      arguments.foldLeft(head.node.hash)((function, argument) => StructuralHash.application(function, argument.hash))
    }
    case _ => node.hash
  }

  lazy val newestVariable: Option[Variable] = this match {
    case Applied(head, arguments) => arguments.map(_.newestVariable).foldLeft(head.node.newestVariable)(Variable.newest)
    case _ => node.newestVariable
  }

  /** Whether the term the value stands for has free variables, as the reference's `has_fvar` finds on it. */
  def hasFreeVariables: Boolean = newestVariable.isDefined

  /** The term the value stands for, its variables as their locals. */
  lazy val term: Expr = this match {
    case Applied(head, arguments) => Expr.applications(head.node.term, arguments.map(_.term))
    case _ => node.term
  }

  /** Whether the two values stand for the same term (`Identity`). */
  def same(other: Value): Boolean = Identity.same(this, other)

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
   * without δ-unfolding. The structure stays a thunk, so that the term the reference would keep is
   * still there.
   */
  case Projection(structure: Name, field: Int, struct: Thunk)

  /** The head as a term of its own. */
  def node: Node = this match {
    case Free(variable) => Node.Free(variable)
    case Constant(name, levels) => Node.Constant(name, levels)
    case Projection(structure, field, struct) => Node.Projection(structure, field, struct)
  }
}

/**
 * A local of the checking context as a value: its type and, for a `let`, its definition, as thunks.
 * Variables are equal iff their locals are.
 */
final class Variable private[semantic] (val local: Local, val tpe: Thunk, val definition: Option[Thunk])(using
  Evaluator
) {

  /** The variable as a term: forcing it is ζ to its definition for a `let`-bound variable, and neutral otherwise. */
  lazy val thunk: Thunk = Thunk.Suspended(Suspension.Given(Node.Free(this)))

  /** Whether the variable was opened after `other`: locals are numbered in the order they are made. */
  private[semantic] def isOpenedAfter(other: Variable): Boolean = local.id.value > other.local.id.value

  override def equals(other: Any): Boolean = other match {
    case that: Variable => local == that.local
    case _ => false
  }

  override def hashCode: Int = local.hashCode
}

object Variable {

  /** The variable opened later, of two that may be missing. */
  def newest(first: Option[Variable], second: Option[Variable]): Option[Variable] = (first, second) match {
    case (Some(left), Some(right)) => if right.isOpenedAfter(left) then second else first
    case _ => first.orElse(second)
  }
}
