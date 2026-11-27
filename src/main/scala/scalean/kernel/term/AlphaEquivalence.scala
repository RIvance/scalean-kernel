package scalean.kernel.term

import scalean.util.Memo

/** Two nodes compared within one equality check, identified by their identities. */
final private class NodePair(val left: Expr, val right: Expr) {
  override def equals(other: Any): Boolean = other match {
    case that: NodePair => (left eq that.left) && (right eq that.right)
    case _ => false
  }

  override def hashCode: Int = 31 * System.identityHashCode(left) + System.identityHashCode(right)
}

/**
 * Alpha-equivalence of terms: structural equality ignoring binder names and binder information.
 * Each pair of nodes is decided once per check, so equal DAGs are compared node by node rather
 * than path by path.
 */
private[term] object AlphaEquivalence {
  def equal(left: Expr, right: Expr): Boolean = {
    val decided = Memo[NodePair, Boolean]()

    def same(left: Expr, right: Expr): Boolean = {
      (left eq right) || (
        left.structuralHash == right.structuralHash &&
        left.looseBVarRange == right.looseBVarRange &&
        decided(NodePair(left, right))(compare(left, right))
      )
    }

    def compare(left: Expr, right: Expr): Boolean = (left, right) match {
      case (Expr.BVar(leftIndex), Expr.BVar(rightIndex)) => leftIndex == rightIndex
      case (Expr.FVar(leftLocal), Expr.FVar(rightLocal)) => leftLocal == rightLocal
      case (Expr.Sort(leftLevel), Expr.Sort(rightLevel)) => leftLevel == rightLevel
      case (Expr.Const(leftName, leftLevels), Expr.Const(rightName, rightLevels)) => {
        leftName == rightName && leftLevels == rightLevels
      }
      case (Expr.Lit(leftLiteral), Expr.Lit(rightLiteral)) => leftLiteral == rightLiteral
      case (Expr.Projection(leftName, leftIndex, leftStruct), Expr.Projection(rightName, rightIndex, rightStruct)) => {
        leftName == rightName && leftIndex == rightIndex && same(leftStruct, rightStruct)
      }
      case (_: Expr.App, _: Expr.App) | (_: Expr.Lambda, _: Expr.Lambda) | (_: Expr.Pi, _: Expr.Pi) |
      (_: Expr.Let, _: Expr.Let) => {
        left.children.lazyZip(right.children).forall(same)
      }
      case _ => false
    }

    same(left, right)
  }
}
