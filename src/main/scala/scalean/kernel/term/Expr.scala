package scalean.kernel.term

import scala.annotation.tailrec
import scala.collection.immutable.BitSet

/** The verdict of a top-down search on one subterm. */
enum Search[+A] {

  /** Record a finding here and do not look inside. */
  case Found(value: A)

  /** Neither record nor look inside. */
  case Skip

  /** Look inside. */
  case Descend
}

/** Which binder a telescope of locals is closed with. */
enum BinderKind {
  case Lambda, Pi
}

/**
 * Kernel terms, locally nameless: bound variables are de Bruijn indices, and checking goes under a
 * binder by instantiating it with a fresh `Local`, which carries its type (and, for `let`, its
 * value).
 *
 * Terms are immutable and share subterms, so a term is a DAG whose unfolding as a tree can be
 * exponentially larger. Every query and transformation therefore works per node:
 *
 *  - the derived properties below are data of each node, computed when it is made from those of
 *    its children, in constant time and without recursion;
 *  - transformations (`instantiate`, `abstractOver`, …) rewrite each shared node once per binder
 *    depth and keep unchanged nodes;
 *  - equality is alpha-equivalence (binder names and binder information are ignored, as in
 *    Lean's `Expr.eqv`), deciding each pair of nodes once.
 */
enum Expr {
  case BVar(index: Int)
  case FVar(local: Local)
  case Sort(level: Level)
  case Const(name: Name, levels: List[Level])
  case App(function: Expr, argument: Expr)
  case Lambda(name: Name, domain: Expr, body: Expr, info: BinderInfo)
  case Pi(name: Name, domain: Expr, body: Expr, info: BinderInfo)
  case Let(name: Name, tpe: Expr, value: Expr, body: Expr)
  case Lit(literal: Literal)
  case Projection(structureName: Name, fieldIndex: Int, struct: Expr)

  /** 1 + the largest index of a loose bound variable; 0 for a closed term. */
  val looseBVarRange: Int = this match {
    case BVar(index) => index + 1
    case App(function, argument) => function.looseBVarRange.max(argument.looseBVarRange)
    case Lambda(_, domain, body, _) => domain.looseBVarRange.max(body.looseBVarRange - 1)
    case Pi(_, domain, body, _) => domain.looseBVarRange.max(body.looseBVarRange - 1)
    case Let(_, tpe, value, body) => tpe.looseBVarRange.max(value.looseBVarRange).max(body.looseBVarRange - 1)
    case Projection(_, _, struct) => struct.looseBVarRange
    case FVar(_) | Sort(_) | Const(_, _) | Lit(_) => 0
  }

  /**
   * The indices of the loose bound variables that occur in this term, counted outside it. Closed
   * terms share the empty set, and a node shares the set of a child that holds all of its own.
   */
  val looseBVars: BitSet = this match {
    case BVar(index) => BitSet(index)
    case App(function, argument) => Expr.union(function.looseBVars, argument.looseBVars)
    case Lambda(_, domain, body, _) => Expr.union(domain.looseBVars, Expr.outside(body.looseBVars))
    case Pi(_, domain, body, _) => Expr.union(domain.looseBVars, Expr.outside(body.looseBVars))
    case Let(_, tpe, value, body) => {
      Expr.union(Expr.union(tpe.looseBVars, value.looseBVars), Expr.outside(body.looseBVars))
    }
    case Projection(_, _, struct) => struct.looseBVars
    case FVar(_) | Sort(_) | Const(_, _) | Lit(_) => BitSet.empty
  }

  val hasFreeVariables: Boolean = this match {
    case FVar(_) => true
    case App(function, argument) => function.hasFreeVariables || argument.hasFreeVariables
    case Lambda(_, domain, body, _) => domain.hasFreeVariables || body.hasFreeVariables
    case Pi(_, domain, body, _) => domain.hasFreeVariables || body.hasFreeVariables
    case Let(_, tpe, value, body) => tpe.hasFreeVariables || value.hasFreeVariables || body.hasFreeVariables
    case Projection(_, _, struct) => struct.hasFreeVariables
    case BVar(_) | Sort(_) | Const(_, _) | Lit(_) => false
  }

  val hasLevelParams: Boolean = this match {
    case Sort(level) => level.hasParameters
    case Const(_, levels) => levels.exists(_.hasParameters)
    case App(function, argument) => function.hasLevelParams || argument.hasLevelParams
    case Lambda(_, domain, body, _) => domain.hasLevelParams || body.hasLevelParams
    case Pi(_, domain, body, _) => domain.hasLevelParams || body.hasLevelParams
    case Let(_, tpe, value, body) => tpe.hasLevelParams || value.hasLevelParams || body.hasLevelParams
    case Projection(_, _, struct) => struct.hasLevelParams
    case BVar(_) | FVar(_) | Lit(_) => false
  }

  /**
   * A 64-bit hash consistent with alpha-equivalence (`StructuralHash`). Equality compares hashes
   * before structure, so distinct terms with equal hashes cost a structural comparison.
   */
  val structuralHash: Long = this match {
    case BVar(index) => StructuralHash.boundVariable(index)
    case FVar(local) => StructuralHash.freeVariable(local)
    case Sort(level) => StructuralHash.sort(level)
    case Const(name, levels) => StructuralHash.constant(name, levels)
    case App(function, argument) => StructuralHash.application(function.structuralHash, argument.structuralHash)
    case Lambda(_, domain, body, _) => StructuralHash.lambda(domain.structuralHash, body.structuralHash)
    case Pi(_, domain, body, _) => StructuralHash.pi(domain.structuralHash, body.structuralHash)
    case Let(_, tpe, value, body) => StructuralHash.let(tpe.structuralHash, value.structuralHash, body.structuralHash)
    case Lit(literal) => StructuralHash.literal(literal)
    case Projection(structureName, fieldIndex, struct) => {
      StructuralHash.projection(structureName, fieldIndex, struct.structuralHash)
    }
  }

  /**
   * A hash of the term's structure in which every bound variable counts alike, so that terms that
   * differ only in the numbering of their bound variables hash alike (the compiler's binder keys).
   */
  val shapeHash: Long = this match {
    case BVar(_) => StructuralHash.boundVariable(0)
    case FVar(_) | Sort(_) | Const(_, _) | Lit(_) => structuralHash
    case App(function, argument) => StructuralHash.application(function.shapeHash, argument.shapeHash)
    case Lambda(_, domain, body, _) => StructuralHash.lambda(domain.shapeHash, body.shapeHash)
    case Pi(_, domain, body, _) => StructuralHash.pi(domain.shapeHash, body.shapeHash)
    case Let(_, tpe, value, body) => StructuralHash.let(tpe.shapeHash, value.shapeHash, body.shapeHash)
    case Projection(structureName, fieldIndex, struct) => {
      StructuralHash.projection(structureName, fieldIndex, struct.shapeHash)
    }
  }

  override def hashCode: Int = java.lang.Long.hashCode(structuralHash)

  override def equals(other: Any): Boolean = other match {
    case that: Expr => (this eq that) || (structuralHash == that.structuralHash && AlphaEquivalence.equal(this, that))
    case _ => false
  }

  /** The immediate subterms, in order. */
  def children: List[Expr] = this match {
    case App(function, argument) => List(function, argument)
    case Lambda(_, domain, body, _) => List(domain, body)
    case Pi(_, domain, body, _) => List(domain, body)
    case Let(_, tpe, value, body) => List(tpe, value, body)
    case Projection(_, _, struct) => List(struct)
    case BVar(_) | FVar(_) | Sort(_) | Const(_, _) | Lit(_) => Nil
  }

  /** The immediate subterms, in order, each with the number of binders it lies under within this term. */
  def childrenUnderBinders: List[(Expr, Int)] = this match {
    case Lambda(_, domain, body, _) => List(domain -> 0, body -> 1)
    case Pi(_, domain, body, _) => List(domain -> 0, body -> 1)
    case Let(_, tpe, value, body) => List(tpe -> 0, value -> 0, body -> 1)
    case _ => children.map(_ -> 0)
  }

  def hasLooseBVars: Boolean = looseBVarRange > 0

  /** The head of an application spine `head a₁ … aₙ`; the term itself if it is no application. */
  def head: Expr = this match {
    case App(function, _) => function.head
    case _ => this
  }

  /** The arguments of an application spine, in application order. */
  def arguments: Vector[Expr] = {
    @tailrec
    def collect(term: Expr, collected: List[Expr]): Vector[Expr] = term match {
      case App(function, argument) => collect(function, argument :: collected)
      case _ => collected.toVector
    }
    collect(this, Nil)
  }

  def argumentCount: Int = this match {
    case App(function, _) => function.argumentCount + 1
    case _ => 0
  }

  def isConstantOf(name: Name): Boolean = this match {
    case Const(constantName, _) => constantName == name
    case _ => false
  }

  /** The constant at the head of an application spine, if the head is a constant. */
  def headConstant: Option[Const] = head match {
    case constant: Const => Some(constant)
    case _ => None
  }

  /** Replaces each loose `#(d+i)` under `d` binders by `values(i)` and lowers the other loose variables. */
  def instantiate(values: IndexedSeq[Expr]): Expr = Binding.instantiate(this, values, reversed = false)

  /** Replaces each loose `#(d+i)` under `d` binders by `values(n-1-i)`: `values` are the innermost-last binders. */
  def instantiateReversed(values: IndexedSeq[Expr]): Expr = Binding.instantiate(this, values, reversed = true)

  /** The body of a binder applied to `value`. */
  def instantiateOne(value: Expr): Expr = Binding.instantiate(this, Vector(value), reversed = false)

  /** Replaces `locals(i)` by `#(d+n-1-i)` under `d` binders: the inverse of `instantiateReversed`. */
  def abstractOver(locals: Seq[Local]): Expr = Binding.abstractOver(this, locals)

  def liftLooseBVars(start: Int, amount: Int): Expr = Binding.shift(this, start, amount)

  def lowerLooseBVars(start: Int, amount: Int): Expr = Binding.shift(this, start, -amount)

  def hasLooseBVar(index: Int): Boolean = Binding.hasLooseBVar(this, index)

  def instantiateLevelParams(substitution: LevelSubstitution): Expr = Binding.instantiateLevelParams(this, substitution)

  /** Whether some subterm, at its binder depth, satisfies the predicate. */
  def existsSubterm(predicate: (Expr, Int) => Boolean): Boolean = Binding.existsSubterm(this, predicate)

  /** The findings of a top-down search, in traversal order (see `Search`). */
  def collect[A](select: (Expr, Int) => Search[A]): Vector[A] = Binding.collect(this)(select)

  /** Top-down rewriting: `rule(subterm, depth)` returns a replacement, or `None` to descend. */
  def rewrite(rule: (Expr, Int) => Option[Expr]): Expr = Binding.rewrite(this)(rule)

  def mentionsConstant(predicate: Name => Boolean): Boolean = existsSubterm { (subterm, _) =>
    subterm match {
      case Const(name, _) => predicate(name)
      case _ => false
    }
  }

  /**
   * Removes `optParam α d`, `autoParam α t`, `outParam α` and `semiOutParam α` at the head,
   * repeatedly (Lean's `Expr.consumeTypeAnnotations`).
   */
  def consumeTypeAnnotations: Expr = this match {
    case App(App(Const(name, _), annotated), _) if name == KnownNames.optParam || name == KnownNames.autoParam => {
      annotated.consumeTypeAnnotations
    }
    case App(Const(name, _), annotated) if name == KnownNames.outParam || name == KnownNames.semiOutParam => {
      annotated.consumeTypeAnnotations
    }
    case _ => this
  }

  override def toString: String = ExprPrinter.render(this, ExprPrinter.diagnosticLength)
}

object Expr {
  val prop: Expr = Sort(Level.Zero)

  /** The union of two sets of loose bound variables; an operand that holds the other is the union. */
  private def union(left: BitSet, right: BitSet): BitSet = {
    if right.subsetOf(left) then left else if left.subsetOf(right) then right else left | right
  }

  /** The loose bound variables of a body under one binder, counted outside the binder. */
  private def outside(body: BitSet): BitSet = {
    if body.forall(_ == 0) then BitSet.empty else (body - 0).map(_ - 1)
  }

  def applications(function: Expr, arguments: Iterable[Expr]): Expr = arguments.foldLeft(function)(App(_, _))

  /**
   * The constants `terms` mention: the constants they refer to, the structures they project and
   * the constants their literals stand for. Each shared node is visited once, without recursion.
   */
  def references(terms: Iterable[Expr]): Set[Name] = Binding.references(terms)

  /** `(x₁ : A₁) → … → body` over the locals; `let`-bound locals become `let`s. */
  def pis(locals: Seq[Local], body: Expr): Expr = bind(locals, body, BinderKind.Pi, dropUnusedLets = false)

  /** `fun (x₁ : A₁) … => body` over the locals; `let`-bound locals become `let`s. */
  def lambdas(locals: Seq[Local], body: Expr): Expr = bind(locals, body, BinderKind.Lambda, dropUnusedLets = false)

  /**
   * Abstracts the locals out of `body` and closes it with binders, innermost last. With
   * `dropUnusedLets`, a `let` whose variable the rest does not use is omitted (the reference's
   * `mk_pi` with `remove_dead_let`).
   */
  def bind(locals: Seq[Local], body: Expr, kind: BinderKind, dropUnusedLets: Boolean): Expr = {
    locals.indices.foldRight(body.abstractOver(locals)) { (position, inner) =>
      val local = locals(position)
      val outer = locals.take(position)
      local.value match {
        case Some(value) => {
          if dropUnusedLets && !inner.hasLooseBVar(0) then inner.lowerLooseBVars(1, 1)
          else Let(local.name, local.tpe.abstractOver(outer), value.abstractOver(outer), inner)
        }
        case None => {
          kind match {
            case BinderKind.Pi => Pi(local.name, local.tpe.abstractOver(outer), inner, local.info)
            case BinderKind.Lambda => Lambda(local.name, local.tpe.abstractOver(outer), inner, local.info)
          }
        }
      }
    }
  }
}
