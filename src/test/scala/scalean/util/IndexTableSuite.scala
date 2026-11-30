package scalean.util

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

/** Index tables, on their own and against a map that holds the same definitions. */
final class IndexTableSuite extends ScalaCheckSuite {

  /** The table of `definitions`, made one definition at a time in the given order. */
  private def defined[T](definitions: Seq[(Long, T)]): IndexTable[T] = {
    definitions.foldLeft(IndexTable.empty[T]) { case (table, (index, value)) =>
      table.define(index, value) match {
        case Result.Ok(extended) => extended
        case Result.Err(problem) => fail(s"defining $index failed: $problem")
      }
    }
  }

  test("indices defined in increasing order from 0 are found, and no others") {
    val table = defined((0L until 10L).map(index => index -> s"v$index"))
    assertEquals((0L until 10L).map(table.get), (0 until 10).map(index => Some(s"v$index")))
    assertEquals(List(-1L, 10L, Long.MaxValue).map(table.get), List(None, None, None))
  }

  test("the values given to a table are at the indices 0 until their number") {
    val table = IndexTable("zero", "one")
    assertEquals(List(0L, 1L, 2L).map(table.get), List(Some("zero"), Some("one"), None))
    assertEquals(IndexTable.empty[String].get(0), None)
  }

  test("indices defined out of order are found, before and after the indices below them are defined") {
    val ahead = defined(List(3L -> "three", 1L -> "one"))
    assertEquals(List(0L, 1L, 2L, 3L).map(ahead.get), List(None, Some("one"), None, Some("three")))
    val complete = defined(List(3L -> "three", 1L -> "one", 2L -> "two", 0L -> "zero", 4L -> "four"))
    assertEquals((0L to 4L).map(complete.get).flatten, Vector("zero", "one", "two", "three", "four"))
  }

  test("sparse indices leave gaps, however large") {
    val table = defined(List(2L -> "two", 4_000_000_000L -> "far", Long.MaxValue -> "last"))
    assertEquals(
      List(0L, 1L, 2L, 3L, 4_000_000_000L, Long.MaxValue).map(table.get),
      List(None, None, Some("two"), None, Some("far"), Some("last"))
    )
  }

  test("an index is defined once, wherever it lies, and keeps its value") {
    val table = defined(List(0L -> "zero", 5L -> "five"))
    assertEquals(table.define(0, "again"), Result.Err(IndexTable.AlreadyDefined(0)))
    assertEquals(table.define(5, "again"), Result.Err(IndexTable.AlreadyDefined(5)))
    val joined = defined(List(1L -> "one", 0L -> "zero"))
    assertEquals(joined.define(1, "again"), Result.Err(IndexTable.AlreadyDefined(1)))
    assertEquals(joined.get(1), Some("one"))
    assertEquals(IndexTable("zero").define(0, "again"), Result.Err(IndexTable.AlreadyDefined(0)))
  }

  test("large tables, defined in increasing and in decreasing order") {
    val size = 1_000_000L
    val increasing = defined((0L until size).map(index => index -> index))
    val decreasing = defined((0L until size).reverse.map(index => index -> index))
    for table <- List(increasing, decreasing) do {
      assertEquals(
        List(0L, size / 2, size - 1, size).map(table.get),
        List(Some(0L), Some(size / 2), Some(size - 1), None)
      )
    }
  }

  private val definitions: Gen[List[(Long, Int)]] = {
    val index = Gen.frequency(8 -> Gen.choose(0L, 64L), 1 -> Gen.choose(0L, Long.MaxValue))
    Gen.listOf(Gen.zip(index, Gen.choose(0, 1000)))
  }

  property("a table holds the first definition of each index, and refuses the others") {
    Prop.forAll(definitions) { definitions =>
      val (table, model) = definitions.foldLeft((IndexTable.empty[Int], Map.empty[Long, Int])) {
        case ((table, model), (index, value)) => {
          table.define(index, value) match {
            case Result.Ok(extended) => {
              assert(!model.contains(index), s"$index is defined twice")
              (extended, model.updated(index, value))
            }
            case Result.Err(problem) => {
              assertEquals(problem, IndexTable.AlreadyDefined(index))
              assert(model.contains(index), s"$index is refused, but not defined")
              (table, model)
            }
          }
        }
      }
      val probes = definitions.map(_._1) ++ (0L to 70L)
      probes.foreach(index => assertEquals(table.get(index), model.get(index), index))
      true
    }
  }
}
