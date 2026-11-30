package scalean.kernel.environment

import munit.FunSuite

import scalean.kernel.Prelude.environment
import scalean.kernel.TermSyntax.name

/** The arguments of applications of recursors, constructors and inductive types, by the parts of their telescopes. */
final class ArgumentsSuite extends FunSuite {
  private val natRecursor = environment.recursor(name("Nat.rec")).get
  private val pair = environment.constructor(name("Prod.mk")).get
  private val equality = environment.inductive(name("Eq")).get

  test("a recursor application: the arguments before the indices, the major premise, and saturation") {
    // Nat.rec motive zero succ n: no parameters or indices, one motive, two minor premises.
    val saturated = RecursorArguments(natRecursor, Vector("motive", "zero", "succ", "n"))
    assert(saturated.isSaturated)
    assertEquals(saturated.major, "n")
    assertEquals(saturated.beforeIndices, Vector("motive", "zero", "succ"))
    assert(!RecursorArguments(natRecursor, Vector("motive", "zero", "succ")).isSaturated)
    assert(!RecursorArguments(natRecursor, Vector("motive", "zero", "succ", "n", "extra")).isSaturated)
  }

  test("a constructor application: its parameters, its fields, and completeness") {
    val complete = ConstructorArguments(pair, Vector("α", "β", "first", "second"))
    assert(complete.isComplete)
    assertEquals((complete.parameters, complete.fields), (Vector("α", "β"), Vector("first", "second")))
    assertEquals(List(0, 1, 2).map(complete.field), List(Some("first"), Some("second"), None))
    assert(!ConstructorArguments(pair, Vector("α", "β", "first")).isComplete)
  }

  test("an inductive type's application: its parameters, and completeness with its indices") {
    // Eq α a b: two parameters and one index.
    val complete = InductiveArguments(equality, Vector("α", "a", "b"))
    assert(complete.isComplete)
    assertEquals(complete.parameters, Vector("α", "a"))
    assert(!InductiveArguments(equality, Vector("α", "a")).isComplete)
  }

  test("a recursor rule takes the last arguments of its constructor's application as the fields") {
    val successor = natRecursor.ruleFor(name("Nat.succ")).get
    assertEquals(successor.fieldsOf(Vector("n")), Some(Vector("n")))
    assertEquals(successor.fieldsOf(Vector.empty[String]), None)
  }
}
