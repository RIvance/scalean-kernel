package scalean.kernel.term

import scala.annotation.tailrec
import scala.collection.Searching.Found
import scala.collection.immutable.{BitSet, SortedSet}
import scala.collection.mutable.ArrayBuffer

import scalean.util.{IdentityKey, Memo}

/**
 * One compilation of a closed term into a `Program` (`Program.of`), in three steps.
 *
 *  1. **Meanings.** The term is walked with the scope of each binder around the current subterm. A
 *     subterm gets a meaning, a number: its constructor over the meanings of its children, where a
 *     bound variable is the scope of its binder. Subterms that mean the same get one meaning, at
 *     whatever de Bruijn indices they were written. A binder opens a scope of its own the first time
 *     its meaning is met; binders are recognised up to the renumbering of their loose variables
 *     (`BinderKey`) together with the scopes those variables refer to, so a binder that means
 *     the same is compiled once. A meaning's home is the innermost scope it mentions, the root for a
 *     closed one.
 *  2. **Plans.** Scope by scope, innermost first. A scope's code holds the meanings at home there
 *     that its body reaches; what its body reaches at other homes are its captures (at the root,
 *     its leaves). A meaning read more than once is shared: bound at its immediate dominator among
 *     the scope's meanings, so that its thunk is made only on a path that reads it. A meaning read
 *     once is written where it is read.
 *  3. **Emission.** Code is written from the plans, with the slots of each frame numbered from its
 *     captures, its argument, and its shares in the order they are bound.
 *
 * The tables and buffers belong to this compilation and are dropped with it. They keep it
 * polynomial: without them a term that shares subterms would be compiled once per path.
 */
final private[term] class Compilation(term: Expr) {
  import Compilation.{BinderKey, Frame, Meaning, Outline, rootScope}

  // Step 1: meanings

  private val meanings = ArrayBuffer[Meaning]()
  private val homes = ArrayBuffer[Int]()
  private val interned = Memo[Meaning, Int]()
  private val binders = Memo[BinderKey, Int]()

  /** The meaning of each node visited, by the node and its home: these determine what it means. */
  private val visited = Memo[(IdentityKey[Expr], Int), Int]()

  /**
   * The outline of each open node visited: a function of the node alone. A node's home is the
   * scope of its smallest loose variable, and a binder's key holds its outline.
   */
  private val outlines = Memo[IdentityKey[Expr], Outline]()

  /** The scopes opened so far; the root is scope 0. */
  private var scopeCount = 1

  private val root: Int = meaningOf(term, Vector.empty)

  /** The meaning of `node` under the binders of `path`, whose scopes are listed outermost first. */
  private def meaningOf(node: Expr, path: Vector[Int]): Int = {
    val home = if node.hasLooseBVars then scopeOf(outlineOf(node).loose.head, path) else rootScope
    visited((IdentityKey(node), home))(describe(node, path, home))
  }

  private def describe(node: Expr, path: Vector[Int], home: Int): Int = node match {
    case Expr.BVar(index) => intern(Meaning.Variable(scopeOf(index, path)), home)
    case Expr.FVar(local) => intern(Meaning.Atom(Leaf.Free(local)), home)
    case Expr.Sort(level) => intern(Meaning.Atom(Leaf.Sort(level)), home)
    case Expr.Const(name, levels) => intern(Meaning.Atom(Leaf.Constant(name, levels)), home)
    case Expr.Lit(literal) => intern(Meaning.Atom(Leaf.Lit(literal)), home)
    case Expr.App(function, argument) => {
      intern(Meaning.Application(meaningOf(function, path), meaningOf(argument, path)), home)
    }
    case Expr.Projection(structure, field, struct) => {
      intern(Meaning.Projection(structure, field, meaningOf(struct, path)), home)
    }
    case Expr.Lambda(name, domain, body, info) => {
      binder(node, path, home)((scope, inner) =>
        Meaning.Lambda(name, meaningOf(domain, path), meaningOf(body, inner), info, scope)
      )
    }
    case Expr.Pi(name, domain, body, info) => {
      binder(node, path, home)((scope, inner) =>
        Meaning.Pi(name, meaningOf(domain, path), meaningOf(body, inner), info, scope)
      )
    }
    case Expr.Let(name, tpe, value, body) => {
      binder(node, path, home)((scope, inner) =>
        Meaning.Let(name, meaningOf(tpe, path), meaningOf(value, path), meaningOf(body, inner), scope)
      )
    }
  }

  /** The meaning of a binder: the one met before that means the same, or a new one with a new scope. */
  private def binder(node: Expr, path: Vector[Int], home: Int)(meaning: (Int, Vector[Int]) => Meaning): Int = {
    val outline = outlineOf(node)
    binders(BinderKey(node, outline, outline.loose.toVector.map(scopeOf(_, path)))) {
      val scope = scopeCount
      scopeCount += 1
      add(meaning(scope, path :+ scope), home)
    }
  }

  private def scopeOf(index: Int, path: Vector[Int]): Int = path(path.size - 1 - index)

  private def outlineOf(node: Expr): Outline = {
    if !node.hasLooseBVars then Outline.closed(node)
    else {
      outlines(IdentityKey(node)) {
        node match {
          case Expr.BVar(index) => Outline.variable(index)
          case Expr.App(function, argument) => Outline.application(outlineOf(function), outlineOf(argument))
          case Expr.Lambda(_, domain, body, _) => Outline.lambda(outlineOf(domain), outlineOf(body))
          case Expr.Pi(_, domain, body, _) => Outline.pi(outlineOf(domain), outlineOf(body))
          case Expr.Let(_, tpe, value, body) => Outline.let(outlineOf(tpe), outlineOf(value), outlineOf(body))
          case Expr.Projection(structure, field, struct) => Outline.projection(structure, field, outlineOf(struct))
          case Expr.FVar(_) | Expr.Sort(_) | Expr.Const(_, _) | Expr.Lit(_) => Outline.closed(node)
        }
      }
    }
  }

  private def intern(meaning: Meaning, home: Int): Int = interned(meaning)(add(meaning, home))

  private def add(meaning: Meaning, home: Int): Int = {
    meanings += meaning
    homes += home
    meanings.size - 1
  }

  // Step 2: plans

  /** The body of each scope's code; the root's is the term. */
  private val bodies: Map[Int, Int] = meanings.flatMap(_.binding).toMap.updated(rootScope, root)

  /** Each scope's captures, by meaning; at the root, its leaves. */
  private val outside = Array.fill(scopeCount)(Vector.empty[Int])

  private val reached = Array.fill(meanings.size)(false)
  private val uses = Array.fill(meanings.size)(0)
  private val readers = Array.fill(meanings.size)(List.empty[Int])
  private val dominator = Array.fill(meanings.size)(-1)
  private val dominatorDepth = Array.fill(meanings.size)(0)

  /** The meanings shared at each meaning, bound in increasing order around its own code. */
  private val shares = Array.fill(meanings.size)(List.empty[Int])

  (scopeCount - 1 to 0 by -1).foreach(plan)

  private def plan(scope: Int): Unit = {
    val local = ArrayBuffer[Int]()
    val found = SortedSet.newBuilder[Int]

    def reach(meaning: Int): Unit = {
      if isSlot(meaning, scope) then {
        if homes(meaning) != scope || scope == rootScope then found += meaning
      } else if !reached(meaning) then {
        reached(meaning) = true
        local += meaning
        reads(meaning).foreach { read =>
          if !isSlot(read, scope) then {
            uses(read) += 1
            readers(read) = meaning :: readers(read)
          }
          reach(read)
        }
      }
    }

    reach(bodies(scope))
    outside(scope) = found.result().toVector
    local.sortInPlace()(using Ordering.Int.reverse).foreach(meaning => dominate(meaning, bodies(scope)))
  }

  /** Places `meaning` in the dominator tree of its scope, whose root is `body`; readers come first. */
  private def dominate(meaning: Int, body: Int): Unit = {
    if meaning == body then {
      dominator(meaning) = meaning
    } else {
      val deepestFirst = readers(meaning).sortBy(reader => -dominatorDepth(reader))
      val immediate = deepestFirst.tail.foldLeft(deepestFirst.head)(commonDominator)
      dominator(meaning) = immediate
      dominatorDepth(meaning) = dominatorDepth(immediate) + 1
      if uses(meaning) > 1 then shares(immediate) = meaning :: shares(immediate)
    }
  }

  @tailrec
  private def commonDominator(left: Int, right: Int): Int = {
    if left == right then left
    else if dominatorDepth(left) >= dominatorDepth(right) then commonDominator(dominator(left), right)
    else commonDominator(left, dominator(right))
  }

  /** What `meaning` reads in its frame: its children, and the captures of a binder's scope. */
  private def reads(meaning: Int): List[Int] = meanings(meaning) match {
    case Meaning.Atom(_) | Meaning.Variable(_) => Nil
    case Meaning.Application(function, argument) => List(function, argument)
    case Meaning.Projection(_, _, struct) => List(struct)
    case Meaning.Lambda(_, domain, _, _, scope) => domain :: outside(scope).toList
    case Meaning.Pi(_, domain, _, _, scope) => domain :: outside(scope).toList
    case Meaning.Let(_, tpe, value, _, scope) => tpe :: value :: outside(scope).toList
  }

  /** Whether `meaning` is read from a slot in `scope`'s frame: a capture, the argument or a leaf. */
  private def isSlot(meaning: Int, scope: Int): Boolean = homes(meaning) != scope || meanings(meaning).isSlot

  // Step 3: emission

  val program: Program = {
    val leaves = outside(rootScope)
    Program(leaves.map(meanings(_).asLeaf), reference(root, Frame.root(leaves)))
  }

  private def reference(meaning: Int, frame: Frame): Code = frame.slot(meaning) match {
    case Some(slot) => Code.Slot(slot)
    case None => code(meaning, frame)
  }

  /** The code of a meaning written in place: the shares it dominates, around its constructor. */
  private def code(meaning: Int, frame: Frame): Code = bind(shares(meaning), frame)(constructor(meaning, _))

  private def bind(pending: List[Int], frame: Frame)(body: Frame => Code): Code = pending match {
    case Nil => body(frame)
    case share :: rest => Code.Share(code(share, frame), bind(rest, frame.bind(share))(body))
  }

  private def constructor(meaning: Int, frame: Frame): Code = meanings(meaning) match {
    case Meaning.Application(function, argument) => {
      Code.Application(reference(function, frame), reference(argument, frame))
    }
    case Meaning.Projection(structure, field, struct) => Code.Projection(structure, field, reference(struct, frame))
    case Meaning.Lambda(name, domain, _, info, scope) => {
      Code.Lambda(name, reference(domain, frame), abstraction(scope, frame), info)
    }
    case Meaning.Pi(name, domain, _, info, scope) => {
      Code.Pi(name, reference(domain, frame), abstraction(scope, frame), info)
    }
    case Meaning.Let(name, tpe, value, _, scope) => {
      Code.Let(name, reference(tpe, frame), reference(value, frame), abstraction(scope, frame))
    }
    case Meaning.Atom(_) | Meaning.Variable(_) => {
      throw IllegalStateException("leaves and variables are read from slots")
    }
  }

  /** The abstraction of `scope`, closed in `frame`. */
  private def abstraction(scope: Int, frame: Frame): Abstraction = {
    val captures = outside(scope)
    val inner = Frame.abstraction(captures, interned.get(Meaning.Variable(scope)))
    Abstraction(captures.map(reference(_, frame)), reference(bodies(scope), inner))
  }
}

private object Compilation {
  val rootScope = 0

  /** What a subterm means. Children are meanings; a bound variable is the scope of its binder. */
  enum Meaning {
    case Atom(leaf: Leaf)
    case Variable(scope: Int)
    case Application(function: Int, argument: Int)
    case Projection(structure: Name, field: Int, struct: Int)
    case Lambda(name: Name, domain: Int, body: Int, info: BinderInfo, scope: Int)
    case Pi(name: Name, domain: Int, body: Int, info: BinderInfo, scope: Int)
    case Let(name: Name, tpe: Int, value: Int, body: Int, scope: Int)

    def isSlot: Boolean = this match {
      case Atom(_) | Variable(_) => true
      case _ => false
    }

    def asLeaf: Leaf = this match {
      case Atom(leaf) => leaf
      case _ => throw IllegalStateException("only an atom is a leaf")
    }

    /** For a binder, the scope it opens and its body there. */
    def binding: Option[(Int, Int)] = this match {
      case Lambda(_, _, body, _, scope) => Some(scope -> body)
      case Pi(_, _, body, _, scope) => Some(scope -> body)
      case Let(_, _, _, body, scope) => Some(scope -> body)
      case _ => None
    }
  }

  /**
   * What the compilation reads of a node besides its meaning: its loose bound variables, counted
   * outside it, and its shape, a hash in which every bound variable counts alike.
   *
   * A closed node's shape is its structural hash, and an open node's combines the shapes of its
   * children. Binders that `Renaming` finds the same therefore have equal shapes: it compares nodes
   * that mention no variable bound outside the two binders by alpha-equivalence, which preserves
   * both hashes, and any other pair it finds the same mentions such a variable on both sides, so
   * both nodes are open and their shapes combine alike.
   */
  final case class Outline(loose: BitSet, shape: Long)

  object Outline {
    def closed(node: Expr): Outline = Outline(BitSet.empty, node.structuralHash)

    def variable(index: Int): Outline = Outline(BitSet(index), StructuralHash.boundVariable(0))

    def application(function: Outline, argument: Outline): Outline = {
      Outline(function.loose | argument.loose, StructuralHash.application(function.shape, argument.shape))
    }

    def lambda(domain: Outline, body: Outline): Outline = {
      Outline(domain.loose | outside(body), StructuralHash.lambda(domain.shape, body.shape))
    }

    def pi(domain: Outline, body: Outline): Outline = {
      Outline(domain.loose | outside(body), StructuralHash.pi(domain.shape, body.shape))
    }

    def let(tpe: Outline, value: Outline, body: Outline): Outline = {
      Outline(tpe.loose | value.loose | outside(body), StructuralHash.let(tpe.shape, value.shape, body.shape))
    }

    def projection(structure: Name, field: Int, struct: Outline): Outline = {
      Outline(struct.loose, StructuralHash.projection(structure, field, struct.shape))
    }

    /** The loose variables of a binder's body, counted outside the binder. */
    private def outside(body: Outline): BitSet = (body.loose - 0).map(_ - 1)
  }

  /**
   * A binder up to an order-preserving renumbering of its loose variables (those of its outline, in
   * increasing order), with the scopes they refer to (`outer`), in the same order: two binders with
   * equal keys mean the same. The `k`-th smallest loose index of one binder stands for the `k`-th
   * smallest of the other, so a binder and the same binder under more binders, its loose indices
   * shifted, are equal keys when their loose variables refer to the same scopes.
   */
  final class BinderKey(val binder: Expr, val outline: Outline, val outer: Vector[Int]) {
    override def equals(other: Any): Boolean = other match {
      case that: BinderKey => {
        outer == that.outer && (
          (binder eq that.binder) || (outline.shape == that.outline.shape && Renaming(this, that).same)
        )
      }
      case _ => false
    }

    override def hashCode: Int = (outline.shape, outer).##
  }

  /**
   * One comparison of two binders with as many loose variables, up to the renumbering of those. Its
   * table remembers the verdict on each pair of nodes at each binder depth, so that shared nodes
   * are compared once per pair rather than once per path.
   */
  final private class Renaming(leftKey: BinderKey, rightKey: BinderKey) {
    private val leftRanks = leftKey.outline.loose.toVector.zipWithIndex.toMap
    private val rightRanks = rightKey.outline.loose.toVector.zipWithIndex.toMap
    private val decided = NodePairMemo[Boolean]()

    def same: Boolean = same(leftKey.binder, rightKey.binder, 0)

    private def same(left: Expr, right: Expr, depth: Int): Boolean = {
      if left.looseBVarRange <= depth && right.looseBVarRange <= depth then left == right
      else decided(left, right, depth)(compare(left, right, depth))
    }

    private def compare(left: Expr, right: Expr, depth: Int): Boolean = (left, right) match {
      case (Expr.BVar(leftIndex), Expr.BVar(rightIndex)) => {
        if leftIndex < depth || rightIndex < depth then leftIndex == rightIndex
        else leftRanks(leftIndex - depth) == rightRanks(rightIndex - depth)
      }
      case (Expr.App(leftFunction, leftArgument), Expr.App(rightFunction, rightArgument)) => {
        same(leftArgument, rightArgument, depth) && same(leftFunction, rightFunction, depth)
      }
      case (Expr.Lambda(_, leftDomain, leftBody, _), Expr.Lambda(_, rightDomain, rightBody, _)) => {
        same(leftDomain, rightDomain, depth) && same(leftBody, rightBody, depth + 1)
      }
      case (Expr.Pi(_, leftDomain, leftBody, _), Expr.Pi(_, rightDomain, rightBody, _)) => {
        same(leftDomain, rightDomain, depth) && same(leftBody, rightBody, depth + 1)
      }
      case (Expr.Let(_, leftType, leftValue, leftBody), Expr.Let(_, rightType, rightValue, rightBody)) => {
        same(leftType, rightType, depth) && same(leftValue, rightValue, depth) && same(leftBody, rightBody, depth + 1)
      }
      case (Expr.Projection(leftName, leftIndex, leftStruct), Expr.Projection(rightName, rightIndex, rightStruct)) => {
        leftName == rightName && leftIndex == rightIndex && same(leftStruct, rightStruct, depth)
      }
      case _ => left == right
    }
  }

  /**
   * The slots of a frame: those holding meanings from outside (captures; at the root, leaves) in
   * increasing order, then the argument, then the shares bound so far.
   */
  final case class Frame(outside: Vector[Int], argument: Option[Int], bound: Map[Int, Int], next: Int) {
    def slot(meaning: Int): Option[Int] = {
      bound.get(meaning).orElse(Option.when(argument.contains(meaning))(outside.size)).orElse {
        outside.search(meaning) match {
          case Found(index) => Some(index)
          case _ => None
        }
      }
    }

    def bind(meaning: Int): Frame = copy(bound = bound.updated(meaning, next), next = next + 1)
  }

  object Frame {

    /** The root frame: its leaves, and no argument. */
    def root(leaves: Vector[Int]): Frame = Frame(leaves, None, Map.empty, leaves.size)

    /** The frame of an abstraction: its captures, then its argument, which `variable` reads if the body mentions it. */
    def abstraction(captures: Vector[Int], variable: Option[Int]): Frame = {
      Frame(captures, variable, Map.empty, captures.size + 1)
    }
  }
}
