package scalean.kernel.semantic

import scala.util.hashing.MurmurHash3

import scalean.kernel.term.Expr
import scalean.util.MemoSet

/**
 * A set of unordered pairs of terms. A pair added for two terms is found again for any two
 * alpha-equivalent terms, however they were built and in either order. A set belongs to the
 * session that keeps it, and holds terms only: no value, thunk or frame that stood for them.
 */
final class TermPairs {
  private val members = MemoSet[TermPairs.Pair]()

  def contains(left: Expr, right: Expr): Boolean = members.contains(TermPairs.Pair(left, right))

  def add(left: Expr, right: Expr): Unit = members.add(TermPairs.Pair(left, right))
}

object TermPairs {

  /**
   * Two terms as an unordered pair: equal to a pair of alpha-equivalent terms, in either order. Its
   * hash, from the terms' structural hashes, is symmetric and, unlike a combination such as `xor`,
   * not constant on pairs of equal terms.
   */
  final private class Pair(val first: Expr, val second: Expr) {
    override def equals(other: Any): Boolean = other match {
      case that: Pair => (first == that.first && second == that.second) ||
        (first == that.second && second == that.first)
      case _ => false
    }

    override def hashCode: Int = {
      MurmurHash3.unorderedHash(
        List(first.structuralHash, second.structuralHash).map(java.lang.Long.hashCode),
        MurmurHash3.setSeed
      )
    }
  }
}
