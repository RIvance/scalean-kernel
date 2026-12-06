package scalean.kernel.semantic

import scalean.kernel.term.{
  Abstraction, BinderInfo, Code, Expr, Leaf, Level, LevelSubstitution, Literal, Name, StructuralHash
}

/**
 * One level of the term a thunk or value stands for, with its children as thunks and closures, the
 * same objects evaluation uses. It mirrors `Expr` case for case, except that a bound variable has no
 * counterpart: inside a closure it is code, and outside one it has been replaced by its thunk.
 *
 * What a node says about its term is computed from what its children say about theirs, which they
 * keep: its hash, its newest free variable and its term each cost one level.
 */
enum Node {
  case Sort(level: Level)
  case Constant(name: Name, levels: List[Level])
  case Lit(literal: Literal)

  /** A variable of the checking context; a `let`-bound one stands for its definition. */
  case Free(variable: Variable)

  case Application(function: Thunk, argument: Thunk)
  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)
  case Pi(name: Name, domain: Thunk, body: Closure, info: BinderInfo)
  case Let(name: Name, tpe: Thunk, value: Thunk, body: Closure)
  case Projection(structure: Name, field: Int, struct: Thunk)

  /** Whether the node is the constant `name`, at any levels. */
  def isConstantOf(name: Name): Boolean = this match {
    case Constant(constant, _) => constant == name
    case _ => false
  }

  /** The structural hash of the term, as `Expr.structuralHash` gives it. */
  def hash: Long = this match {
    case Sort(level) => StructuralHash.sort(level)
    case Constant(name, levels) => StructuralHash.constant(name, levels)
    case Lit(literal) => StructuralHash.literal(literal)
    case Free(variable) => StructuralHash.freeVariable(variable.local)
    case Application(function, argument) => StructuralHash.application(function.hash, argument.hash)
    case Lambda(_, domain, body, _) => StructuralHash.lambda(domain.hash, body.hash)
    case Pi(_, domain, body, _) => StructuralHash.pi(domain.hash, body.hash)
    case Let(_, tpe, value, body) => StructuralHash.let(tpe.hash, value.hash, body.hash)
    case Projection(structure, field, struct) => StructuralHash.projection(structure, field, struct.hash)
  }

  /** The free variable of the term that was opened last, if the term has free variables. */
  def newestVariable: Option[Variable] = this match {
    case Sort(_) | Constant(_, _) | Lit(_) => None
    case Free(variable) => Some(variable)
    case Application(function, argument) => Variable.newest(function.newestVariable, argument.newestVariable)
    case Lambda(_, domain, body, _) => Variable.newest(domain.newestVariable, body.newestVariable)
    case Pi(_, domain, body, _) => Variable.newest(domain.newestVariable, body.newestVariable)
    case Let(_, tpe, value, body) => {
      Variable.newest(Variable.newest(tpe.newestVariable, value.newestVariable), body.newestVariable)
    }
    case Projection(_, _, struct) => struct.newestVariable
  }

  /** The term, its variables as their locals. */
  def term: Expr = this match {
    case Sort(level) => Expr.Sort(level)
    case Constant(name, levels) => Expr.Const(name, levels)
    case Lit(literal) => Expr.Lit(literal)
    case Free(variable) => variable.local.toExpr
    case Application(function, argument) => Expr.App(function.term, argument.term)
    case Lambda(name, domain, body, info) => Expr.Lambda(name, domain.term, body.term, info)
    case Pi(name, domain, body, info) => Expr.Pi(name, domain.term, body.term, info)
    case Let(name, tpe, value, body) => Expr.Let(name, tpe.term, value.term, body.term)
    case Projection(structure, field, struct) => Expr.Projection(structure, field, struct.term)
  }
}

/** What a suspended thunk is made from. */
enum Suspension {

  /** Code in a frame. */
  case Delayed(code: Code, frame: Frame)

  /** A leaf of a program, at the universe levels its program is activated at. */
  case Instantiated(leaf: Leaf, levels: LevelSubstitution)

  /** A node known at once: a variable, or a projection that reduction or conversion takes. */
  case Given(node: Node)

  /** The node the suspension stands for. */
  def node(using session: Evaluator): Node = this match {
    case Delayed(code, frame) => session.node(code, frame)
    case Instantiated(leaf, levels) => session.leafNode(leaf, levels)
    case Given(node) => node
  }
}

/**
 * A call-by-need term of one session (`session`): its unreduced node and its value, each computed
 * once, when first asked for. Everything else a thunk knows is derived from its node and kept: its
 * hash, its term, its newest free variable and its types. Its state is lazy fields only.
 */
sealed abstract class Thunk(using val session: Evaluator) {

  /** One level of the unreduced term the thunk stands for. */
  def node: Node

  /** The value: the term in weak head normal form without δ. */
  def force: Value

  def hash: Long

  def term: Expr

  def newestVariable: Option[Variable]

  /** The type of the term the thunk stands for, which is known to be well typed. */
  def tpe: Value

  /** The type of the term the thunk stands for, once inference has verified that it is well typed. */
  def checked: Value

  def hasFreeVariables: Boolean = newestVariable.isDefined

  /** Whether the two thunks stand for the same unreduced term (`Identity`). */
  def same(other: Thunk): Boolean = Identity.same(this, other)

  override def toString: String = term.toString
}

object Thunk {

  /**
   * A thunk made from a suspension. `node` is the suspension's only reader, so Scala drops the
   * field once the node is made: a thunk that has been looked at no longer holds its frame. `force`
   * evaluates the node, so evaluation and identity see the same children.
   */
  final class Suspended private[semantic] (suspension: Suspension)(using Evaluator) extends Thunk {
    lazy val node: Node = suspension.node
    lazy val force: Value = session.evaluate(node)
    lazy val hash: Long = node.hash
    lazy val term: Expr = node.term
    lazy val newestVariable: Option[Variable] = node.newestVariable
    lazy val tpe: Value = session.computeType(node)
    lazy val checked: Value = session.computeCheckedType(node)
  }

  /** A value computed elsewhere: a reduct put back into a spine, a reduced side of a comparison. */
  final class Evaluated private[semantic] (val force: Value) extends Thunk(using force.session) {
    lazy val node: Node = force.node
    def hash: Long = force.hash
    def term: Expr = force.term
    def newestVariable: Option[Variable] = force.newestVariable
    def tpe: Value = force.tpe
    def checked: Value = force.tpe
  }

  /** A value as a thunk. */
  def ready(value: Value): Thunk = Evaluated(value)
}

/**
 * One activation of code: a program's root frame holds its leaves, and the frame of a closure
 * entered holds the closure's captures, then its argument. Each share met on the way binds the next
 * slot. No frame refers to another.
 */
final class Frame private[semantic] (slots: Vector[Thunk]) {
  def apply(slot: Int): Thunk = slots(slot)

  def bind(thunk: Thunk): Frame = Frame(slots :+ thunk)
}

/**
 * A binder's body: an abstraction closed over exactly the thunks it reads (`captures`), with no link
 * to the frame it was closed in. What it knows about the term under its binder is kept as it is for
 * a thunk, from its code and its captures.
 */
final class Closure private[semantic] (val abstraction: Abstraction, val captures: Vector[Thunk])(using
  session: Evaluator
) {

  /** The frame of the body, with `argument` for the binder's variable. */
  private def enter(argument: Thunk): Frame = Frame(captures :+ argument)

  /** The value of the body with `argument` for the binder's variable. */
  def instance(argument: Thunk): Value = session.valueOf(abstraction.body, enter(argument))

  /** The body with `argument` for the binder's variable, evaluated when forced. */
  def delayInstance(argument: Thunk): Thunk = session.delay(abstraction.body, enter(argument))

  /** Whether the body mentions the binder's variable. */
  def mentionsArgument: Boolean = abstraction.mentionsArgument

  /** The structural hash of the body under its binder (`Abstraction.hash`). */
  lazy val hash: Long = abstraction.hash(captures.map(_.hash))

  lazy val newestVariable: Option[Variable] = captures.map(_.newestVariable).foldLeft(None)(Variable.newest)

  /** The body as a term with the binder's variable `#0`. */
  lazy val term: Expr = abstraction.term(captures.map(_.term))
}

object Closure {

  /**
   * `body` closed over `variable`: entered with an argument, it gives `body` with the argument for
   * the variable, the parts that mention the variable evaluated again (`Closing`).
   */
  private[kernel] def over(variable: Variable, body: Value): Closure = {
    Closing(variable, Thunk.ready(body))(using body.session).closure
  }

  /** The body of `fun x => function x`, the η-expansion of `function`. */
  private[kernel] def etaOf(function: Thunk): Closure = {
    Closure(appliedToArgument, Vector(function))(using function.session)
  }

  /** `f x` over a frame holding `f`, then `x`. */
  private val appliedToArgument = Abstraction(Vector(Code.Slot(0)), Code.Application(Code.Slot(0), Code.Slot(1)))
}
