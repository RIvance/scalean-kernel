package scalean.kernel.term

/**
 * Literal values of terms: natural numbers and strings. A number hashes by a bounded part of it
 * (`Natural.hash`), as the reference's numbers hash by their lowest word, so that hashing a term
 * costs the same whatever the size of its literals.
 */
enum Literal {
  case NatValue(value: Natural)
  case StringValue(value: String)

  override def hashCode: Int = this match {
    case NatValue(value) => value.hash
    case StringValue(value) => value.hashCode
  }

  /** The type of the literal: `Nat` or `String`. */
  def typeName: Name = this match {
    case NatValue(_) => KnownNames.nat
    case StringValue(_) => KnownNames.string
  }

  /** The constants the literal stands for: its type and the constants of its constructor forms. */
  def constants: List[Name] = this match {
    case NatValue(_) => List(KnownNames.nat, KnownNames.natZero, KnownNames.natSucc)
    case StringValue(_) => {
      List(
        KnownNames.string,
        KnownNames.stringOfList,
        KnownNames.char,
        KnownNames.charOfNat,
        KnownNames.listNil,
        KnownNames.listCons
      )
    }
  }

  /**
   * The literal as constructor applications: `0` is `Nat.zero`, `n + 1` is `Nat.succ n`, and a
   * string is `String.ofList [Char.ofNat c₁, …, Char.ofNat cₙ]` over its Unicode code points.
   */
  def constructorForm: Expr = this match {
    case NatValue(value) => {
      value.predecessor match {
        case None => Expr.Const(KnownNames.natZero, Nil)
        case Some(predecessor) => Expr.App(Expr.Const(KnownNames.natSucc, Nil), Expr.Lit(NatValue(predecessor)))
      }
    }
    case StringValue(value) => {
      val char = Expr.Const(KnownNames.char, Nil)
      val nil: Expr = Expr.App(Expr.Const(KnownNames.listNil, List(Level.Zero)), char)
      val cons = Expr.App(Expr.Const(KnownNames.listCons, List(Level.Zero)), char)
      val characters = value.codePoints().toArray.toList.map { codePoint =>
        Expr.App(Expr.Const(KnownNames.charOfNat, Nil), Expr.Lit(NatValue(Natural.fromLong(codePoint.toLong).get)))
      }
      val list = characters.foldRight(nil)((character, tail) => Expr.applications(cons, List(character, tail)))
      Expr.App(Expr.Const(KnownNames.stringOfList, Nil), list)
    }
  }

  override def toString: String = this match {
    case NatValue(value) => value.show
    case StringValue(value) => s"\"$value\""
  }
}
