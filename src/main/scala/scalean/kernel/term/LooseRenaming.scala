package scalean.kernel.term

import scalean.util.Memo

/**
 * Alpha-equivalence of terms up to an order-preserving renumbering of their loose bound variables:
 * the `k`-th smallest loose index of one term stands for the `k`-th smallest of the other. A term
 * and the same term under more binders, with its loose indices shifted, are equivalent. Two terms
 * so equivalent, each over entries for its loose bound variables in the order of their indices,
 * stand for the same term when the entries do.
 */
object LooseRenaming {
  def equivalent(left: Expr, right: Expr): Boolean = {
    (left eq right) || (
      left.shapeHash == right.shapeHash &&
      left.looseBVars.size == right.looseBVars.size &&
      Comparison(left, right).same(left, right, 0)
    )
  }

  /**
   * One comparison of two terms. Its table remembers the verdict on each pair of nodes at each
   * binder depth, so that shared nodes are compared once per pair rather than once per path.
   */
  final private class Comparison(leftRoot: Expr, rightRoot: Expr) {
    private val leftRanks = leftRoot.looseBVars.toVector.zipWithIndex.toMap
    private val rightRanks = rightRoot.looseBVars.toVector.zipWithIndex.toMap
    private val decided = Memo[(Identity, Identity, Int), Boolean]()

    def same(left: Expr, right: Expr, depth: Int): Boolean = {
      if left.looseBVarRange <= depth && right.looseBVarRange <= depth then left == right
      else decided((Identity(left), Identity(right), depth))(compare(left, right, depth))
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
}
