package scalean.kernel.term

import munit.FunSuite

final class NameSuite extends FunSuite {
  test("names built from the same segments are equal and hash alike") {
    val first = Name.of("Nat", "add")
    val second = Name.Anonymous.str("Nat").str("add")
    assertEquals(first, second)
    assertEquals(first.hashCode, second.hashCode)
    assertNotEquals(first, Name.of("Nat", "sub"))
    assertNotEquals(Name.of("a").num(Natural.one), Name.of("a").str("1"))
  }

  test("prefix queries and replacement follow the segment structure") {
    val nested = Name.of("_nested", "List_1", "cons")
    assert(Name.of("_nested").isPrefixOf(nested))
    assert(nested.isPrefixOf(nested))
    assert(!Name.of("List").isPrefixOf(nested))
    assertEquals(nested.replacePrefix(Name.of("_nested", "List_1"), Name.of("List")), Name.of("List", "cons"))
    assertEquals(Name.of("Tree", "node").replacePrefix(Name.of("List"), Name.of("X")), Name.of("Tree", "node"))
  }

  test("index suffixes extend the last string segment") {
    assertEquals(Name.of("u").withIndexSuffix(1), Name.of("u_1"))
    assertEquals(Name.of("Tree", "rec").withIndexSuffix(2), Name.of("Tree", "rec_2"))
  }

  test("appending a name puts its segments after the prefix") {
    assertEquals(Name.of("_nested").append(Name.of("List")), Name.of("_nested", "List"))
    assertEquals(Name.of("A", "B").toString, "A.B")
  }
}
