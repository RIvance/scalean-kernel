package scalean.kernel.semantic

import scalean.kernel.term.{BinderInfo, Name}
import scalean.util.{IdentityKey, MemoSet}

/**
 * Identity of the terms that thunks and values stand for: the unreduced terms, with the terms of
 * their parts in place, compared level by level through their nodes and without forcing anything.
 * This is the reference's quick check on syntax; like `Expr` equality it ignores binder names and
 * annotations.
 *
 * The same object stands for the same term, and terms whose hashes differ are different, so most
 * comparisons end at the first level. Two closures of one abstraction are the same when their
 * captures are, since the abstraction reads every capture; closures of different abstractions are
 * entered with one fresh variable and their bodies compared.
 */
private[semantic] object Identity {
  def same(left: Thunk, right: Thunk): Boolean = Comparison().thunks(left, right)

  def same(left: Value, right: Value): Boolean = {
    (left eq right) || (left.hash == right.hash && Comparison().nodes(left.node, right.node))
  }

  /**
   * One comparison. Its set holds the pairs of thunks and of closures it has passed, so that a part
   * shared on both sides is compared once rather than once per path. A pair met again holds: had it
   * failed, the comparison, a conjunction, would have ended there.
   */
  final private class Comparison {
    private val passed = MemoSet[(IdentityKey[AnyRef], IdentityKey[AnyRef])]()

    def thunks(left: Thunk, right: Thunk): Boolean = {
      (left eq right) || (left.hash == right.hash && pass(left, right)(nodes(left.node, right.node)))
    }

    def nodes(left: Node, right: Node): Boolean = (left, right) match {
      case (Node.Sort(leftLevel), Node.Sort(rightLevel)) => leftLevel == rightLevel
      case (Node.Constant(leftName, leftLevels), Node.Constant(rightName, rightLevels)) => {
        leftName == rightName && leftLevels == rightLevels
      }
      case (Node.Lit(leftLiteral), Node.Lit(rightLiteral)) => leftLiteral == rightLiteral
      case (Node.Free(leftVariable), Node.Free(rightVariable)) => leftVariable == rightVariable
      case (Node.Application(leftFunction, leftArgument), Node.Application(rightFunction, rightArgument)) => {
        thunks(leftArgument, rightArgument) && thunks(leftFunction, rightFunction)
      }
      case (Node.Lambda(name, leftDomain, leftBody, info), Node.Lambda(_, rightDomain, rightBody, _)) => {
        thunks(leftDomain, rightDomain) && closures(leftBody, rightBody, name, leftDomain, info)
      }
      case (Node.Pi(name, leftDomain, leftBody, info), Node.Pi(_, rightDomain, rightBody, _)) => {
        thunks(leftDomain, rightDomain) && closures(leftBody, rightBody, name, leftDomain, info)
      }
      case (Node.Let(name, leftType, leftValue, leftBody), Node.Let(_, rightType, rightValue, rightBody)) => {
        thunks(leftType, rightType) && thunks(leftValue, rightValue) &&
        closures(leftBody, rightBody, name, leftType, BinderInfo.Default)
      }
      case (
        Node.Projection(leftStructure, leftField, leftStruct),
        Node.Projection(rightStructure, rightField, rightStruct)
      ) => {
        leftStructure == rightStructure && leftField == rightField && thunks(leftStruct, rightStruct)
      }
      case _ => false
    }

    /** Two bodies under binders whose variable is named `name` and has the type `domain`. */
    private def closures(left: Closure, right: Closure, name: Name, domain: Thunk, info: BinderInfo): Boolean = {
      (left eq right) ||
      (left.hash == right.hash && pass(left, right) {
        if left.abstraction eq right.abstraction then {
          left.captures.lazyZip(right.captures).forall(thunks)
        } else {
          val variable = domain.session.freshVariable(name, domain, info).thunk
          thunks(left.delayInstance(variable), right.delayInstance(variable))
        }
      })
    }

    private def pass(left: AnyRef, right: AnyRef)(compare: => Boolean): Boolean = {
      val pair = (IdentityKey(left), IdentityKey(right))
      passed.contains(pair) || {
        passed.add(pair)
        compare
      }
    }
  }
}
