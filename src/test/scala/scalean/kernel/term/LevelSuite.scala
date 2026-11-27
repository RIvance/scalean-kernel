package scalean.kernel.term

import munit.FunSuite

final class LevelSuite extends FunSuite {
  private val u = Level.Param(Name.of("u"))
  private val v = Level.Param(Name.of("v"))

  test("the simplifying constructors match the reference kernel") {
    assertEquals(Level.max(Level.ofNat(1), Level.ofNat(3)), Level.ofNat(3))
    assertEquals(Level.max(u, u), u)
    assertEquals(Level.max(Level.Zero, u), u)
    assertEquals(Level.max(u.succ, u), u.succ)
    assertEquals(Level.max(u, Level.Max(u, v)), Level.Max(u, v))
    assertEquals(Level.max(u, v), Level.Max(u, v))
    assertEquals(Level.imax(u, Level.Zero), Level.Zero)
    assertEquals(Level.imax(u, v.succ), Level.Max(u, v.succ))
    assertEquals(Level.imax(Level.one, v), v)
    assertEquals(Level.imax(u, v), Level.IMax(u, v))
  }

  test("zero tests are decided for every valuation") {
    assert(Level.IMax(u, Level.Zero).isAlwaysZero)
    assert(Level.Max(u, v.succ).isNeverZero)
    assert(!Level.IMax(Level.one, u).isNeverZero)
    assert(!Level.IMax(Level.one, u).isAlwaysZero)
  }

  test("instantiation keeps unchanged nodes and simplifies changed ones") {
    val level = Level.Max(u, v)
    assert(level.instantiate(LevelSubstitution.of(List(Name.of("w")), List(Level.Zero))) eq level)
    assertEquals(level.instantiate(LevelSubstitution.of(List(Name.of("u")), List(Level.Zero))), v)
    assertEquals(
      Level.IMax(u, v).instantiate(LevelSubstitution.of(List(Name.of("v")), List(Level.one))),
      Level.Max(u, Level.one)
    )
  }

  test("parameters are listed in order of first occurrence") {
    assertEquals(Level.Max(Level.IMax(v, u), Level.Succ(v)).parameters, List(Name.of("v"), Name.of("u")))
    assertEquals(Level.ofNat(3).parameters, Nil)
  }
}
