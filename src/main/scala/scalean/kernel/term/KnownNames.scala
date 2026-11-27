package scalean.kernel.term

/**
 * The single table of names with fixed meaning to the kernel.
 *
 * The first group names constants of Lean's prelude that the kernel interprets: literal types and
 * their operations, `Eq` (the quotient package presupposes it), the quotient constants, the type
 * annotations that recursor generation removes, and `eagerReduce`. The second group records the
 * reference kernel's naming conventions for what it generates: generated constants and their
 * universe parameters are compared by name, so their names are observable. The binder names of
 * generated terms are not, since equality ignores binder names; they follow the reference so that
 * generated terms read as Lean's do.
 */
object KnownNames {
  val nat: Name = Name.of("Nat")
  val natZero: Name = Name.of("Nat", "zero")
  val natSucc: Name = Name.of("Nat", "succ")
  val natAdd: Name = Name.of("Nat", "add")
  val natSub: Name = Name.of("Nat", "sub")
  val natMul: Name = Name.of("Nat", "mul")
  val natDiv: Name = Name.of("Nat", "div")
  val natMod: Name = Name.of("Nat", "mod")
  val natGcd: Name = Name.of("Nat", "gcd")
  val natBeq: Name = Name.of("Nat", "beq")
  val natBle: Name = Name.of("Nat", "ble")
  val natPow: Name = Name.of("Nat", "pow")
  val natLand: Name = Name.of("Nat", "land")
  val natLor: Name = Name.of("Nat", "lor")
  val natXor: Name = Name.of("Nat", "xor")
  val natShiftLeft: Name = Name.of("Nat", "shiftLeft")
  val natShiftRight: Name = Name.of("Nat", "shiftRight")

  val boolTrue: Name = Name.of("Bool", "true")
  val boolFalse: Name = Name.of("Bool", "false")

  val string: Name = Name.of("String")
  val stringOfList: Name = Name.of("String", "ofList")
  val char: Name = Name.of("Char")
  val charOfNat: Name = Name.of("Char", "ofNat")
  val listNil: Name = Name.of("List", "nil")
  val listCons: Name = Name.of("List", "cons")

  val eq: Name = Name.of("Eq")
  val quot: Name = Name.of("Quot")
  val quotMk: Name = Name.of("Quot", "mk")
  val quotLift: Name = Name.of("Quot", "lift")
  val quotInd: Name = Name.of("Quot", "ind")

  val optParam: Name = Name.of("optParam")
  val autoParam: Name = Name.of("autoParam")
  val outParam: Name = Name.of("outParam")
  val semiOutParam: Name = Name.of("semiOutParam")
  val eagerReduce: Name = Name.of("eagerReduce")

  /** The recursor of an inductive type `T` is `T.rec`; auxiliary ones are `T.rec_1`, `T.rec_2`, … */
  def recursorOf(inductive: Name): Name = inductive.str("rec")

  /** Auxiliary types replacing nested occurrences of `I` are named `_nested.I_1`, `_nested.I_2`, … */
  val nestedPrefix: Name = Name.of("_nested")

  /** The universe parameter of a recursor that eliminates into any sort: `u`, or `u_1`, `u_2`, … if taken. */
  val eliminationUniverse: Name = Name.of("u")

  /** The universe parameters of the quotient constants: `Quot.{u}`, `Quot.lift.{u, v}`. */
  val quotientUniverse: Name = Name.of("u")
  val quotientLiftUniverse: Name = Name.of("v")

  /** Binder names of generated recursors: motives, the major premise, induction hypotheses. */
  val motive: Name = Name.of("motive")
  val majorPremise: Name = Name.of("t")
  val inductionHypothesisSuffix: String = "_ih"

  /**
   * Binder names of the quotient signatures: the carrier `α` and its relation `r`, the result `β`
   * and the function `f` of a lift, the proof `h` it takes, elements `a` and `b`, and a quotient
   * value `q`.
   */
  val quotientCarrier: Name = Name.of("α")
  val quotientRelation: Name = Name.of("r")
  val quotientResult: Name = Name.of("β")
  val quotientFunction: Name = Name.of("f")
  val quotientProof: Name = Name.of("h")
  val quotientElement: Name = Name.of("a")
  val quotientOtherElement: Name = Name.of("b")
  val quotientValue: Name = Name.of("q")
}
