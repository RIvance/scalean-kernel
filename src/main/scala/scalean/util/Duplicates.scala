package scalean.util

import scala.annotation.tailrec

object Duplicates {

  /** The first value that occurs a second time, in order of occurrence. */
  def first[A](values: IterableOnce[A]): Option[A] = {
    @tailrec
    def search(remaining: Iterator[A], seen: Set[A]): Option[A] = {
      if !remaining.hasNext then {
        None
      } else {
        val value = remaining.next()
        if seen.contains(value) then Some(value) else search(remaining, seen + value)
      }
    }
    search(values.iterator, Set.empty)
  }
}
