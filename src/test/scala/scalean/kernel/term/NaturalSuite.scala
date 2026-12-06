package scalean.kernel.term

import munit.FunSuite

final class NaturalSuite extends FunSuite {
  private def nat(value: Long): Natural = Natural.fromLong(value).get

  test("decimal parsing accepts digits only") {
    assertEquals(Natural.fromDecimal("12345678901234567890123").map(_.show), Some("12345678901234567890123"))
    assertEquals(Natural.fromDecimal(""), None)
    assertEquals(Natural.fromDecimal("-1"), None)
    assertEquals(Natural.fromDecimal("1e3"), None)
  }

  test("operations follow Lean's total Nat semantics") {
    assertEquals(nat(3).monus(nat(5)), Natural.zero)
    assertEquals(nat(7).divide(Natural.zero), Natural.zero)
    assertEquals(nat(7).modulo(Natural.zero), nat(7))
    assertEquals(nat(12).gcd(nat(18)), nat(6))
    assertEquals(nat(42).shiftRight(Natural.fromDecimal("18446744073709551616").get), Natural.zero)
    assertEquals(nat(3).shiftLeft(4), nat(48))
    assertEquals(nat(2).power(10), nat(1024))
    assertEquals(nat(0).predecessor, None)
    assertEquals(nat(256).byteSize, 2L)
  }

  test("a number hashes by its length and lowest bits, and so does its literal") {
    val low = nat(2).power(200).plus(nat(5))
    val high = low.plus(nat(2).power(150))
    assertEquals(low.hash, high.hash)
    assertNotEquals(low, high)
    assertEquals(Literal.NatValue(low).hashCode, Literal.NatValue(high).hashCode)
    assertNotEquals(Literal.NatValue(low), Literal.NatValue(high))
    assertNotEquals(low.hash, low.plus(Natural.one).hash)
    assertNotEquals(low.hash, low.shiftLeft(1).hash)
  }
}
