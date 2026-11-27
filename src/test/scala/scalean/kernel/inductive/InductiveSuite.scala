package scalean.kernel.inductive

import munit.FunSuite

import scalean.kernel.TestKernel
import scalean.kernel.contract.Admission
import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{InductiveError, KernelError}
import scalean.kernel.environment.{ConstantInfo, Declaration, Environment}
import scalean.kernel.term.{Expr, KnownNames, Level}

final class InductiveSuite extends FunSuite {
  private def admission(declaration: Declaration): Admission = TestKernel.add(environment, declaration)

  private def recursorOf(admission: Admission, dotted: String): ConstantInfo.Recursor = {
    admission.environment.recursor(name(dotted)).getOrElse(fail(s"no recursor $dotted"))
  }

  private def invalid(declaration: Declaration): InductiveError = TestKernel.rejection(environment, declaration) match {
    case KernelError.InvalidInductive(error) => error
    case other => fail(s"unexpected error $other")
  }

  test("a type's constants come in order: types, constructors, recursors") {
    val admitted = TestKernel.add(Environment.empty, declarations.head)
    assertEquals(admitted.constants.map(_.name.toString), Vector("Nat", "Nat.zero", "Nat.succ", "Nat.rec"))
  }

  test("Nat.rec has the motive, the minor premises and the rules of the reference") {
    val natRec = environment.recursor(name("Nat.rec")).get
    val motiveType = arrow(nat, sort(u))
    def succMinor(motive: Expr): Expr = pi("n", nat)(n => arrow(motive(n), motive(succ(n))))
    val expectedType = implicitPi("motive", motiveType) { motive =>
      pi("zero", motive(zero))(_ => pi("succ", succMinor(motive))(_ => pi("t", nat)(t => motive(t))))
    }
    val zeroRule = lambda("motive", motiveType) { motive =>
      lambda("zero", motive(zero))(zeroCase => lambda("succ", succMinor(motive))(_ => zeroCase))
    }
    val succRule = lambda("motive", motiveType) { motive =>
      lambda("zero", motive(zero)) { zeroCase =>
        lambda("succ", succMinor(motive)) { succCase =>
          lambda("n", nat)(n => succCase(n, const("Nat.rec", u)(motive, zeroCase, succCase, n)))
        }
      }
    }
    assertEquals(natRec.levelParams, List(name("u")))
    assertEquals(natRec.tpe, expectedType)
    assertEquals(natRec.rules.map(_.rhs), List(zeroRule, succRule))
    assertEquals(natRec.rules.map(_.fieldCount), List(0, 1))
    assertEquals((natRec.parameterCount, natRec.indexCount, natRec.motiveCount, natRec.minorCount), (0, 0, 1, 2))
    assert(!natRec.isK)
  }

  test("Eq.rec is K-like and its universe avoids the type's universe parameter") {
    val eqRec = environment.recursor(name("Eq.rec")).get
    val u1 = param("u_1")
    val expected = implicitPi("α", sort(u)) { alpha =>
      implicitPi("a", alpha) { a =>
        implicitPi("motive", pi("b", alpha)(b => arrow(const("Eq", u)(alpha, a, b), sort(u1)))) { motive =>
          pi("refl", motive(a, const("Eq.refl", u)(alpha, a))) { _ =>
            implicitPi("b", alpha)(b => pi("t", const("Eq", u)(alpha, a, b))(t => motive(b, t)))
          }
        }
      }
    }
    assertEquals(eqRec.levelParams, List(name("u_1"), name("u")))
    assertEquals(eqRec.tpe, expected)
    assert(eqRec.isK)
  }

  test("propositions eliminate into every universe only when their data is determined") {
    val (a, b) = ("a", "b")
    def connective(dotted: String, constructors: (String, (Expr, Expr) => Expr)*): Declaration = {
      val tpe = pi(a, prop)(_ => pi(b, prop)(_ => prop))
      val introductions = constructors.map { (constructor, fields) =>
        constructor -> implicitPi(a, prop)(left => implicitPi(b, prop)(right => fields(left, right)))
      }
      inductive(Nil, 2, inductiveType(dotted, tpe, introductions*))
    }
    val or = connective(
      "Or",
      "Or.inl" -> ((left, right) => arrow(left, const("Or")(left, right))),
      "Or.inr" -> ((left, right) => arrow(right, const("Or")(left, right)))
    )
    val and = connective("And", "And.intro" -> ((left, right) => arrow(left, arrow(right, const("And")(left, right)))))
    val exists = inductive(
      List("u"),
      2,
      inductiveType(
        "Exists",
        implicitPi("α", sort(u))(alpha => arrow(arrow(alpha, prop), prop)),
        "Exists.intro" -> implicitPi("α", sort(u)) { alpha =>
          implicitPi("p", arrow(alpha, prop))(p => pi("w", alpha)(w => arrow(p(w), const("Exists", u)(alpha, p))))
        }
      )
    )
    assertEquals(recursorOf(admission(or), "Or.rec").levelParams, Nil)
    assertEquals(recursorOf(admission(and), "And.rec").levelParams, List(name("u")))
    assertEquals(recursorOf(admission(exists), "Exists.rec").levelParams, List(name("u")))
    assertEquals(recursorOf(admission(exists), "Exists.rec").motiveCount, 1)
    assert(environment.recursor(name("True.rec")).get.isK)
  }

  test("mutual types share their motives and minor premises") {
    val (even, odd) = (const("Even"), const("Odd"))
    val declaration = inductive(
      Nil,
      0,
      inductiveType(
        "Even",
        arrow(nat, prop),
        "Even.zero" -> even(zero),
        "Even.succ" -> pi("n", nat)(n => arrow(odd(n), even(succ(n))))
      ),
      inductiveType("Odd", arrow(nat, prop), "Odd.succ" -> pi("n", nat)(n => arrow(even(n), odd(succ(n)))))
    )
    val admitted = admission(declaration)
    assertEquals(
      admitted.constants.map(_.name.toString),
      Vector("Even", "Odd", "Even.zero", "Even.succ", "Odd.succ", "Even.rec", "Odd.rec")
    )
    val evenRec = recursorOf(admitted, "Even.rec")
    val expected = implicitPi("motive_1", pi("n", nat)(n => arrow(even(n), prop))) { evenMotive =>
      implicitPi("motive_2", pi("n", nat)(n => arrow(odd(n), prop))) { oddMotive =>
        pi("zero", evenMotive(zero, const("Even.zero"))) { _ =>
          val evenSucc = pi("n", nat) { n =>
            pi("a", odd(n))(proof => arrow(oddMotive(n, proof), evenMotive(succ(n), const("Even.succ")(n, proof))))
          }
          val oddSucc = pi("n", nat) { n =>
            pi("a", even(n))(proof => arrow(evenMotive(n, proof), oddMotive(succ(n), const("Odd.succ")(n, proof))))
          }
          pi("succ", evenSucc)(_ =>
            pi("succ", oddSucc)(_ => pi("n", nat)(n => pi("t", even(n))(t => evenMotive(n, t))))
          )
        }
      }
    }
    assertEquals(evenRec.levelParams, Nil)
    assertEquals(evenRec.tpe, expected)
    assertEquals(recursorOf(admitted, "Odd.rec").majorInductive, Some(name("Odd")))
  }

  test("nested occurrences become auxiliary types, restored in the recursors") {
    val tree = const("Tree")
    val listOfTrees = list(tree)
    val admitted = admission(inductive(Nil, 0, inductiveType("Tree", type0, "Tree.node" -> arrow(listOfTrees, tree))))
    assertEquals(admitted.constants.map(_.name.toString), Vector("Tree", "Tree.node", "Tree.rec", "Tree.rec_1"))
    val treeType = admitted.environment.inductive(name("Tree")).get
    assertEquals((treeType.nestedCount, treeType.all, treeType.isRecursive), (1, List(name("Tree")), true))

    def recursorType(conclusion: (Expr, Expr) => Expr): Expr = {
      implicitPi("motive_1", arrow(tree, sort(u))) { treeMotive =>
        implicitPi("motive_2", arrow(listOfTrees, sort(u))) { listMotive =>
          val node =
            pi("a", listOfTrees)(children => arrow(listMotive(children), treeMotive(const("Tree.node")(children))))
          val cons = pi("head", tree) { head =>
            pi("tail", listOfTrees) { tail =>
              arrow(
                treeMotive(head),
                arrow(listMotive(tail), listMotive(const("List.cons", Level.Zero)(tree, head, tail)))
              )
            }
          }
          pi("node", node) { _ =>
            pi("nil", listMotive(const("List.nil", Level.Zero)(tree)))(_ =>
              pi("cons", cons)(_ => conclusion(treeMotive, listMotive))
            )
          }
        }
      }
    }
    val (treeRec, listRec) = (recursorOf(admitted, "Tree.rec"), recursorOf(admitted, "Tree.rec_1"))
    assertEquals(treeRec.tpe, recursorType((treeMotive, _) => pi("t", tree)(t => treeMotive(t))))
    assertEquals(listRec.tpe, recursorType((_, listMotive) => pi("t", listOfTrees)(t => listMotive(t))))
    assertEquals(listRec.rules.map(_.constructor), List(name("List.nil"), name("List.cons")))
    assertEquals(listRec.all, List(name("Tree")))
    val mentionsAuxiliary = admitted.constants.exists { constant =>
      constant.tpe.mentionsConstant(KnownNames.nestedPrefix.isPrefixOf) ||
      (constant match {
        case recursor: ConstantInfo.Recursor =>
          recursor.rules.exists(_.rhs.mentionsConstant(KnownNames.nestedPrefix.isPrefixOf))
        case _ => false
      })
    }
    assert(!mentionsAuxiliary)
  }

  test("a constructor taking a function into the type makes it reflexive") {
    val tree = const("W")
    val admitted = admission(inductive(
      Nil,
      0,
      inductiveType("W", type0, "W.leaf" -> tree, "W.sup" -> arrow(arrow(nat, tree), tree))
    ))
    val treeType = admitted.environment.inductive(name("W")).get
    assert(treeType.isReflexive && treeType.isRecursive)
    val binders = telescope(recursorOf(admitted, "W.rec").tpe)
    val motive = binders(0).toExpr
    val expected = pi("f", arrow(nat, tree))(f => arrow(pi("a", nat)(a => motive(f(a))), motive(const("W.sup")(f))))
    assertEquals(binders(2).tpe, expected)
  }

  test("ill-formed declarations are rejected with the rule they violate") {
    val (bad, small, wrong, family, reserved, nested) =
      (const("Bad"), const("Small"), const("Wrong"), const("T"), const("R"), const("N"))
    assertEquals(
      invalid(inductive(Nil, 0, inductiveType("Bad", type0, "Bad.mk" -> arrow(arrow(bad, nat), bad)))),
      InductiveError.NonPositiveOccurrence(name("Bad.mk"), 0)
    )
    assertEquals(
      invalid(inductive(Nil, 0, inductiveType("Small", type0, "Small.mk" -> arrow(type0, small)))),
      InductiveError.FieldUniverseTooLarge(name("Small.mk"), 0)
    )
    assertEquals(
      invalid(inductive(Nil, 0, inductiveType("Wrong", type0, "Wrong.mk" -> arrow(wrong, nat)))),
      InductiveError.InvalidReturnType(name("Wrong.mk"))
    )
    assertEquals(
      invalid(inductive(
        Nil,
        1,
        inductiveType("T", arrow(nat, type0), "T.mk" -> pi("n", nat)(n => arrow(family(succ(n)), family(n))))
      )),
      InductiveError.NonUniformOccurrence(name("T.mk"), name("T"))
    )
    assertEquals(
      invalid(inductive(Nil, 0, inductiveType("R", type0, "R.mk" -> arrow(const("_nested.List_1"), reserved)))),
      InductiveError.ReservedNestedPrefix(name("R.mk"))
    )
    assertEquals(
      invalid(inductive(Nil, 0, inductiveType("A", type0), inductiveType("B", prop))),
      InductiveError.UniverseMismatch(name("B"))
    )
    assertEquals(
      invalid(inductive(
        Nil,
        0,
        inductiveType("N", type0, "N.mk" -> pi("α", type0)(alpha => arrow(list(prod(alpha, nested)), nested)))
      )),
      InductiveError.NestedParameterWithLooseVariables(name("List"))
    )
  }

  test("mutual types with a nested occurrence share one auxiliary block") {
    val (a, b) = (const("A"), const("B"))
    val declaration = inductive(
      Nil,
      0,
      inductiveType("A", type0, "A.mk" -> arrow(list(b), a)),
      inductiveType("B", type0, "B.leaf" -> b, "B.node" -> arrow(a, b))
    )
    val admitted = admission(declaration)
    assertEquals(
      admitted.constants.map(_.name.toString),
      Vector("A", "B", "A.mk", "B.leaf", "B.node", "A.rec", "B.rec", "A.rec_1")
    )
    val listRecursor = recursorOf(admitted, "A.rec_1")
    assertEquals((listRecursor.motiveCount, listRecursor.minorCount), (3, 5))
    assertEquals(listRecursor.all, List(name("A"), name("B")))
    assertEquals(telescope(listRecursor.tpe).last.tpe, list(b))
  }

  test("an occurrence nested twice yields an auxiliary type per level, outermost first") {
    val rose = const("Rose")
    val admitted =
      admission(inductive(Nil, 0, inductiveType("Rose", type0, "Rose.node" -> arrow(list(list(rose)), rose))))
    assertEquals(
      admitted.constants.map(_.name.toString),
      Vector("Rose", "Rose.node", "Rose.rec", "Rose.rec_1", "Rose.rec_2")
    )
    assertEquals(admitted.environment.inductive(name("Rose")).get.nestedCount, 2)
    assertEquals(telescope(recursorOf(admitted, "Rose.rec_1").tpe).last.tpe, list(list(rose)))
    assertEquals(telescope(recursorOf(admitted, "Rose.rec_2").tpe).last.tpe, list(rose))
    assertEquals(recursorOf(admitted, "Rose.rec_2").rules.map(_.constructor), List(name("List.nil"), name("List.cons")))
  }

  test("indexed families quantify their motives over the indices") {
    val vector = (alpha: Expr, length: Expr) => const("Vec")(alpha, length)
    val declaration = inductive(
      Nil,
      1,
      inductiveType(
        "Vec",
        pi("α", type0)(_ => arrow(nat, type0)),
        "Vec.nil" -> pi("α", type0)(alpha => vector(alpha, zero)),
        "Vec.cons" -> pi("α", type0) { alpha =>
          implicitPi("n", nat)(n => pi("head", alpha)(_ => pi("tail", vector(alpha, n))(_ => vector(alpha, succ(n)))))
        }
      )
    )
    val recursor = recursorOf(admission(declaration), "Vec.rec")
    assertEquals((recursor.parameterCount, recursor.indexCount, recursor.minorCount), (1, 1, 2))
    val binders = telescope(recursor.tpe)
    val (alpha, motive) = (binders(0).toExpr, binders(1).toExpr)
    assertEquals(binders(1).tpe, pi("n", nat)(n => arrow(vector(alpha, n), sort(u))))
    val consMinor = implicitPi("n", nat) { n =>
      pi("head", alpha) { head =>
        pi("tail", vector(alpha, n)) { tail =>
          arrow(motive(n, tail), motive(succ(n), const("Vec.cons")(alpha, n, head, tail)))
        }
      }
    }
    assertEquals(binders(3).tpe, consMinor)
    assertEquals(recursor.rules.map(_.fieldCount), List(0, 3))
  }

  test("unsafe blocks skip positivity and are usable only from unsafe declarations") {
    val bad = const("Loop")
    val unsafeBlock = Declaration.InductiveDeclaration(
      Nil,
      0,
      List(inductiveType("Loop", type0, "Loop.mk" -> arrow(arrow(bad, nat), bad))),
      isUnsafe = true
    )
    val admitted = admission(unsafeBlock)
    assert(admitted.environment.inductive(name("Loop")).get.isUnsafe)
    assertEquals(
      TestKernel.rejection(admitted.environment, axiom("l", bad)),
      KernelError.UnsafeReference(name("Loop"))
    )
  }

  test("names are fresh and parameters agree") {
    val tree = const("T")
    assertEquals(
      TestKernel.rejection(environment, inductive(Nil, 0, inductiveType("T", type0, "T.a" -> tree, "T.a" -> tree))),
      KernelError.AlreadyDeclared(name("T.a"))
    )
    assertEquals(
      TestKernel.rejection(environment, inductive(Nil, 0, inductiveType("T", type0, "Nat.zero" -> tree))),
      KernelError.AlreadyDeclared(name("Nat.zero"))
    )
    val withRecursorName = TestKernel.admit(environment, axiom("T.rec", prop))
    assertEquals(
      TestKernel.rejection(withRecursorName, inductive(Nil, 0, inductiveType("T", type0, "T.a" -> tree))),
      KernelError.AlreadyDeclared(name("T.rec"))
    )
    assertEquals(
      invalid(inductive(Nil, 2, inductiveType("T", arrow(nat, type0)))),
      InductiveError.ParameterCountMismatch(name("T"))
    )
    assertEquals(
      invalid(inductive(
        Nil,
        2,
        inductiveType("T", arrow(nat, arrow(nat, type0)), "T.a" -> pi("n", nat)(n => tree(n)))
      )),
      InductiveError.NonUniformOccurrence(name("T.a"), name("T"))
    )
    assertEquals(
      TestKernel.rejection(environment, inductive(Nil, 0, inductiveType("T", sort(u)))),
      KernelError.UndeclaredLevelParameter(name("u"))
    )
  }

  test("blocks have types, a parameter count and the same parameters") {
    assertEquals(invalid(inductive(Nil, 0)), InductiveError.EmptyBlock)
    assertEquals(
      invalid(Declaration.InductiveDeclaration(Nil, -1, List(inductiveType("T", type0)), isUnsafe = false)),
      InductiveError.InvalidParameterCount(-1)
    )
    assertEquals(
      invalid(inductive(Nil, 1, inductiveType("A", arrow(nat, type0)), inductiveType("B", arrow(bool, type0)))),
      InductiveError.ParameterMismatch(name("B"))
    )
  }

  test("a block type may occur in a field only as the result of its Π binders") {
    val former = TestKernel.admit(environment, axiom("F", arrow(type0, type0)))
    val tree = const("T")
    val declaration = inductive(Nil, 0, inductiveType("T", type0, "T.mk" -> arrow(const("F")(tree), tree)))
    assertEquals(
      TestKernel.rejection(former, declaration),
      KernelError.InvalidInductive(InductiveError.InvalidOccurrence(name("T.mk"), 0))
    )
  }
}
