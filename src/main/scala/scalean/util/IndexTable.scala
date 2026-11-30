package scalean.util

import scala.annotation.tailrec
import scala.collection.immutable.LongMap

/**
 * A table of values at natural-number indices. Each index is defined at most once and keeps its
 * value; indices may be defined in any order and may leave gaps, and an index that is not defined
 * has no value.
 *
 * The table is made for indices defined mostly in increasing order from 0: each such index costs a
 * few bytes, and defining or looking it up takes effectively constant time. An index defined before
 * some index below it costs more space, and time logarithmic in the number of such indices, until
 * every index below it is defined.
 */
final class IndexTable[T] private (prefix: Vector[T], waiting: LongMap[T]) {
  // `prefix` holds the values at the indices 0 until its size; `waiting` holds those at the other
  // defined indices, which all lie above the size of `prefix`.

  /** The value at `index`, if the index is defined. */
  def get(index: Long): Option[T] = {
    if 0 <= index && index < prefix.size then Some(prefix(index.toInt)) else waiting.get(index)
  }

  /** The table with `value` at the natural-number `index`, or that the index is already defined. */
  def define(index: Long, value: T): Result[IndexTable[T], IndexTable.AlreadyDefined] = {
    require(index >= 0, s"$index is not a natural-number index")
    if get(index).isDefined then Result.Err(IndexTable.AlreadyDefined(index))
    else if index == prefix.size then Result.Ok(new IndexTable(prefix :+ value, waiting).withWaitingJoined)
    else Result.Ok(new IndexTable(prefix, waiting.updated(index, value)))
  }

  /** The same table, with every waiting index whose predecessors are all defined moved into the prefix. */
  @tailrec
  private def withWaitingJoined: IndexTable[T] = waiting.get(prefix.size) match {
    case Some(next) => new IndexTable(prefix :+ next, waiting.removed(prefix.size)).withWaitingJoined
    case None => this
  }
}

object IndexTable {

  /** An index that a table already defines, defined again. */
  final case class AlreadyDefined(index: Long)

  /** The table that defines no index. */
  def empty[T]: IndexTable[T] = new IndexTable(Vector.empty, LongMap.empty)

  /** The table of `values` at the indices 0 until their number. */
  def apply[T](values: T*): IndexTable[T] = new IndexTable(values.toVector, LongMap.empty)
}
