package scalean.kernel.semantic

import scalean.kernel.term.{Expr, Level, Literal, Local, Name}
import scalean.util.{IdentityKey, Memo}

/**
 * Alpha-equivalence of the terms that thunks and values stand for: the terms with their
 * environments substituted, as the reference's instantiation builds them, compared without
 * building them and without forcing anything. This is the reference's quick check on syntax. A
 * bound variable stands for its entry's term, so a term over an environment and a value built
 * another way are equal when they stand for the same term.
 *
 * Structural hashes (`Value.structuralHash`, `Thunk.structuralHash`) of the terms decide most
 * comparisons; equal hashes are confirmed by walking both terms.
 */
object SyntacticEquality {
  def equal(left: Thunk, right: Thunk): Boolean = {
    (left eq right) || (
      left.structuralHash == right.structuralHash &&
      Comparison().same(View.Suspended(left), View.Suspended(right))
    )
  }

  def equal(left: Value, right: Value): Boolean = {
    (left eq right) || (left.structuralHash == right.structuralHash && Comparison().same(View.of(left), View.of(right)))
  }

  /** Something that stands for a term. */
  private enum View {

    /** The term a thunk stands for, by its origin. */
    case Suspended(thunk: Thunk)

    /**
     * `term` with `env` substituted for its loose bound variables beyond its first `binders`, which
     * are binders of the terms compared.
     */
    case Term(term: Expr, env: Env, binders: Int)

    /** `head` applied to the first `count` of `arguments`. */
    case Spine(head: Head, arguments: Vector[Thunk], count: Int)

    /** A sort, a literal, a λ or a Π. */
    case Whole(value: Value)

    /** The view as a key, by the identity of its parts. */
    def key: View.Key = this match {
      case Suspended(thunk) => View.Key.Suspended(IdentityKey(thunk))
      case Term(term, env, binders) => View.Key.Term(IdentityKey(term), IdentityKey(env), binders)
      case Spine(head, arguments, count) => View.Key.Spine(head, IdentityKey(arguments), count)
      case Whole(value) => View.Key.Whole(IdentityKey(value))
    }
  }

  private object View {
    def of(value: Value): View = value match {
      case Value.Applied(head, arguments) => Spine(head, arguments, arguments.size)
      case _ => Whole(value)
    }

    /**
     * A view by the identity of its parts. The parts of views never change, so views with the same
     * parts stand for the same term, and a verdict on a pair of keys holds for good.
     */
    enum Key {
      case Suspended(thunk: IdentityKey[Thunk])
      case Term(term: IdentityKey[Expr], env: IdentityKey[Env], binders: Int)
      case Spine(head: Head, arguments: IdentityKey[Vector[Thunk]], count: Int)
      case Whole(value: IdentityKey[Value])
    }
  }

  /** The outermost node of the term a view stands for, with its children as views. */
  private enum Node {

    /** A binder of the terms compared, by its de Bruijn index. */
    case Bound(index: Int)

    case Free(local: Local)
    case Sort(level: Level)
    case Constant(name: Name, levels: List[Level])
    case Lit(literal: Literal)
    case App(function: View, argument: View)
    case Lambda(domain: View, body: View)
    case Pi(domain: View, body: View)
    case Let(tpe: View, value: View, body: View)
    case Projection(structure: Name, field: Int, struct: View)
  }

  /**
   * One comparison. Its table remembers the verdict on each pair of views compared, by their keys
   * (`View.Key`), so that shared parts are compared once per pair rather than once per path.
   */
  final private class Comparison {
    private val decided = Memo[(View.Key, View.Key), Boolean]()

    def same(left: View, right: View): Boolean = (left, right) match {
      case (View.Suspended(leftThunk), View.Suspended(rightThunk)) => {
        (leftThunk eq rightThunk) || (
          leftThunk.structuralHash == rightThunk.structuralHash &&
          decided((left.key, right.key))(compare(left, right))
        )
      }
      case _ => decided((left.key, right.key))(compare(left, right))
    }

    private def compare(left: View, right: View): Boolean = (left, right) match {
      case (View.Term(leftTerm, leftEnv, leftBinders), View.Term(rightTerm, rightEnv, rightBinders))
      if (leftTerm eq rightTerm) && leftBinders == rightBinders && agree(leftTerm, leftEnv, rightEnv, leftBinders) => {
        true
      }
      case _ => nodes(expose(left), expose(right))
    }

    /**
     * Whether two environments substitute the same terms into `term`, under `binders` binders of
     * its own: the same universe levels if it has universe parameters, and the same terms for the
     * other loose bound variables that occur in it.
     */
    private def agree(term: Expr, left: Env, right: Env, binders: Int): Boolean = {
      (left eq right) || (
        (!term.hasLevelParams || left.levels == right.levels) &&
        term.looseBVars.forall { index =>
          index < binders || same(
            View.Suspended(left.entry(index - binders).value),
            View.Suspended(right.entry(index - binders).value)
          )
        }
      )
    }

    private def nodes(left: Node, right: Node): Boolean = (left, right) match {
      case (Node.Bound(leftIndex), Node.Bound(rightIndex)) => leftIndex == rightIndex
      case (Node.Free(leftLocal), Node.Free(rightLocal)) => leftLocal == rightLocal
      case (Node.Sort(leftLevel), Node.Sort(rightLevel)) => leftLevel == rightLevel
      case (Node.Constant(leftName, leftLevels), Node.Constant(rightName, rightLevels)) => {
        leftName == rightName && leftLevels == rightLevels
      }
      case (Node.Lit(leftLiteral), Node.Lit(rightLiteral)) => leftLiteral == rightLiteral
      case (Node.App(leftFunction, leftArgument), Node.App(rightFunction, rightArgument)) => {
        same(leftArgument, rightArgument) && same(leftFunction, rightFunction)
      }
      case (Node.Lambda(leftDomain, leftBody), Node.Lambda(rightDomain, rightBody)) => {
        same(leftDomain, rightDomain) && same(leftBody, rightBody)
      }
      case (Node.Pi(leftDomain, leftBody), Node.Pi(rightDomain, rightBody)) => {
        same(leftDomain, rightDomain) && same(leftBody, rightBody)
      }
      case (Node.Let(leftType, leftValue, leftBody), Node.Let(rightType, rightValue, rightBody)) => {
        same(leftType, rightType) && same(leftValue, rightValue) && same(leftBody, rightBody)
      }
      case (
        Node.Projection(leftStructure, leftField, leftStruct),
        Node.Projection(rightStructure, rightField, rightStruct)
      ) => {
        leftStructure == rightStructure && leftField == rightField && same(leftStruct, rightStruct)
      }
      case _ => false
    }

    private def expose(view: View): Node = view match {
      case View.Suspended(thunk) => {
        thunk.origin match {
          case Origin.Delayed(env, term) => exposeTerm(term, env, 0)
          case Origin.Ready(value) => expose(View.of(value))
          case Origin.Defined(variable, _) => Node.Free(variable.local)
        }
      }
      case View.Term(term, env, binders) => exposeTerm(term, env, binders)
      case View.Spine(head, arguments, count) => {
        if count > 0 then Node.App(View.Spine(head, arguments, count - 1), View.Suspended(arguments(count - 1)))
        else {
          head match {
            case Head.Free(variable) => Node.Free(variable.local)
            case Head.Constant(name, levels) => Node.Constant(name, levels)
            case Head.Projection(structure, field, struct) => Node.Projection(structure, field, View.Suspended(struct))
          }
        }
      }
      case View.Whole(value) => {
        value match {
          case Value.Sort(level) => Node.Sort(level)
          case Value.Lit(literal) => Node.Lit(literal)
          case Value.Pi(_, domain, Closure.Body(env, body), _) => {
            Node.Pi(View.Suspended(domain), View.Term(body, env, 1))
          }
          case Value.Lambda(_, domain, Closure.Body(env, body), _) => {
            Node.Lambda(View.Suspended(domain), View.Term(body, env, 1))
          }
          case Value.Applied(head, arguments) => expose(View.Spine(head, arguments, arguments.size))
        }
      }
    }

    private def exposeTerm(term: Expr, env: Env, binders: Int): Node = term match {
      case Expr.BVar(index) => {
        if index < binders then Node.Bound(index) else expose(View.Suspended(env.entry(index - binders).value))
      }
      case Expr.FVar(local) => Node.Free(local)
      case Expr.Sort(level) => Node.Sort(level.instantiate(env.levels))
      case Expr.Const(name, levels) => Node.Constant(name, levels.map(_.instantiate(env.levels)))
      case Expr.Lit(literal) => Node.Lit(literal)
      case Expr.App(function, argument) => {
        Node.App(View.Term(function, env, binders), View.Term(argument, env, binders))
      }
      case Expr.Lambda(_, domain, body, _) => {
        Node.Lambda(View.Term(domain, env, binders), View.Term(body, env, binders + 1))
      }
      case Expr.Pi(_, domain, body, _) => Node.Pi(View.Term(domain, env, binders), View.Term(body, env, binders + 1))
      case Expr.Let(_, tpe, value, body) => {
        Node.Let(View.Term(tpe, env, binders), View.Term(value, env, binders), View.Term(body, env, binders + 1))
      }
      case Expr.Projection(structure, field, struct) => {
        Node.Projection(structure, field, View.Term(struct, env, binders))
      }
    }
  }
}

/**
 * A value as a key that stands for its term: keys are equal when their terms are alpha-equivalent
 * (`SyntacticEquality`), and hash by the terms' structural hashes. A fact about a term, keyed so,
 * is found again for every value of the same term, however it was built.
 */
final class SyntacticKey(val value: Value) {
  override def equals(other: Any): Boolean = other match {
    case that: SyntacticKey => SyntacticEquality.equal(value, that.value)
    case _ => false
  }

  override def hashCode: Int = java.lang.Long.hashCode(value.structuralHash)
}
