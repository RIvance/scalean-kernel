package scalean.util

import scala.util.hashing.MurmurHash3

/**
 * An unordered pair, equal to the pair with its members swapped. Its hash is symmetric and, unlike
 * a combination such as `xor`, not constant on pairs of members with equal hashes, so tables of
 * pairs spread evenly.
 */
final case class UnorderedPair[+A](first: A, second: A) {
  override def equals(other: Any): Boolean = other match {
    case that: UnorderedPair[?] => {
      (first == that.first && second == that.second) || (first == that.second && second == that.first)
    }
    case _ => false
  }

  override def hashCode: Int = MurmurHash3.unorderedHash(List(first.##, second.##), MurmurHash3.setSeed)
}
