package scalean.kernel.term

import scalean.util.{IdentityKey, Memo}

/**
 * A closed term compiled for evaluation: code over the slots of a frame, in which sharing is
 * explicit.
 *
 * A frame is one activation of a piece of code. The root frame holds the program's leaves; the
 * frame of an abstraction holds its captures, then its argument. Each `Share` met on the way binds
 * the next slot. A subterm used more than once is bound once and read by slot, and a subterm that
 * does not mention a binder is bound outside it, in the frame of the innermost binder it mentions,
 * and captured by the abstractions in between: each abstraction holds exactly the thunks its body
 * reads. Slots are counted within one frame, so code means the same wherever it occurs.
 *
 * A program holds nothing of a checking session: it is a function of its term (`Program.of`), and
 * reading it back gives that term again.
 */
final class Program private[term] (val leaves: Vector[Leaf], val body: Code) {

  /** The term the program was compiled from, up to alpha-equivalence. */
  def term: Expr = Program.Reading(TermAlgebra.terms).root(this, leaves.map(_.term))
}

object Program {

  /** The program of a closed term. */
  def of(term: Expr): Program = {
    require(!term.hasLooseBVars, "only a closed term is compiled")
    Compilation(term).program
  }

  /** What a slot holds while code is read back: a closed term, the variable of a binder, or code in a frame. */
  private enum Entry[A] {
    case Closed(term: A)

    /** The variable of a binder that lies under `depth` binders. */
    case Variable(depth: Int)
    case Term(code: Code, frame: Vector[Entry[A]])
  }

  /**
   * One reading of code back into the term it stands for, built by `algebra`: as a term, or as its
   * structural hash. A slot is read where it is used, at that place's binder depth, so its bound
   * variables are de Bruijn indices there. The tables remember each frame and each slot's term at
   * each depth, so that a slot used repeatedly at one depth is read once, and nothing is read at a
   * depth where it is not used.
   */
  final private[term] class Reading[A](algebra: TermAlgebra[A]) {
    private val terms = Memo[(IdentityKey[Entry[A]], Int), A]()

    /**
     * The frames this reading makes, by what determines their entries: a frame and the value of a
     * share bound in it, or an abstraction entered from a frame at a depth. Code read again in a
     * frame then binds the same entries and finds their terms in `terms`; with new frames at each
     * read, the shares in a slot read at two depths would each be read twice, and shares nested in
     * one another exponentially often.
     */
    private val shared = Memo[(IdentityKey[Vector[Entry[A]]], IdentityKey[Code]), Vector[Entry[A]]]()
    private val entered = Memo[(IdentityKey[Abstraction], IdentityKey[Vector[Entry[A]]], Int), Vector[Entry[A]]]()

    /** The term of a program whose leaves stand for the closed terms `leaves`. */
    def root(program: Program, leaves: Vector[A]): A = read(program.body, leaves.map(Entry.Closed(_)), 0)

    /** The body of `abstraction` under its binder, its captures standing for the closed terms `captured`. */
    def body(abstraction: Abstraction, captured: Vector[A]): A = {
      read(abstraction.body, captured.map(Entry.Closed(_)) :+ Entry.Variable(0), 1)
    }

    private def read(code: Code, frame: Vector[Entry[A]], depth: Int): A = code match {
      case Code.Slot(index) => at(frame(index), depth)
      case Code.Application(function, argument) => {
        algebra.application(read(function, frame, depth), read(argument, frame, depth))
      }
      case Code.Lambda(name, domain, body, info) => {
        algebra.lambda(name, read(domain, frame, depth), inside(body, frame, depth), info)
      }
      case Code.Pi(name, domain, body, info) => {
        algebra.pi(name, read(domain, frame, depth), inside(body, frame, depth), info)
      }
      case Code.Let(name, tpe, value, body) => {
        algebra.let(name, read(tpe, frame, depth), read(value, frame, depth), inside(body, frame, depth))
      }
      case Code.Projection(structure, field, struct) => algebra.projection(structure, field, read(struct, frame, depth))
      case Code.Share(value, body) => {
        val bound = shared((IdentityKey(frame), IdentityKey(value)))(frame :+ Entry.Term(value, frame))
        read(body, bound, depth)
      }
    }

    /** The body of an abstraction closed in `frame`, under one more binder. */
    private def inside(abstraction: Abstraction, frame: Vector[Entry[A]], depth: Int): A = {
      val inner = entered((IdentityKey(abstraction), IdentityKey(frame), depth)) {
        val captured = abstraction.captures.map {
          case Code.Slot(index) => frame(index)
          case capture => Entry.Term(capture, frame)
        }
        captured :+ Entry.Variable(depth)
      }
      read(abstraction.body, inner, depth + 1)
    }

    private def at(entry: Entry[A], depth: Int): A = entry match {
      case Entry.Closed(term) => term
      case Entry.Variable(binder) => algebra.boundVariable(depth - 1 - binder)
      case Entry.Term(code, frame) => terms((IdentityKey(entry), depth))(read(code, frame, depth))
    }
  }
}

/** How a term is built from its parts, in a representation `A`: the term itself, or its structural hash. */
private[term] trait TermAlgebra[A] {
  def boundVariable(index: Int): A
  def application(function: A, argument: A): A
  def lambda(name: Name, domain: A, body: A, info: BinderInfo): A
  def pi(name: Name, domain: A, body: A, info: BinderInfo): A
  def let(name: Name, tpe: A, value: A, body: A): A
  def projection(structure: Name, field: Int, struct: A): A
}

private[term] object TermAlgebra {
  val terms: TermAlgebra[Expr] = new TermAlgebra[Expr] {
    def boundVariable(index: Int): Expr = Expr.BVar(index)
    def application(function: Expr, argument: Expr): Expr = Expr.App(function, argument)
    def lambda(name: Name, domain: Expr, body: Expr, info: BinderInfo): Expr = Expr.Lambda(name, domain, body, info)
    def pi(name: Name, domain: Expr, body: Expr, info: BinderInfo): Expr = Expr.Pi(name, domain, body, info)
    def let(name: Name, tpe: Expr, value: Expr, body: Expr): Expr = Expr.Let(name, tpe, value, body)
    def projection(structure: Name, field: Int, struct: Expr): Expr = Expr.Projection(structure, field, struct)
  }

  /** `Expr.structuralHash`, computed without building the term. */
  val hashes: TermAlgebra[Long] = new TermAlgebra[Long] {
    def boundVariable(index: Int): Long = StructuralHash.boundVariable(index)
    def application(function: Long, argument: Long): Long = StructuralHash.application(function, argument)
    def lambda(name: Name, domain: Long, body: Long, info: BinderInfo): Long = StructuralHash.lambda(domain, body)
    def pi(name: Name, domain: Long, body: Long, info: BinderInfo): Long = StructuralHash.pi(domain, body)
    def let(name: Name, tpe: Long, value: Long, body: Long): Long = StructuralHash.let(tpe, value, body)
    def projection(structure: Name, field: Int, struct: Long): Long = {
      StructuralHash.projection(structure, field, struct)
    }
  }
}

/** A leaf of a program: what a root frame starts with, and the only place a universe level occurs. */
enum Leaf {
  case Sort(level: Level)
  case Constant(name: Name, levels: List[Level])
  case Lit(literal: Literal)
  case Free(local: Local)

  def term: Expr = this match {
    case Sort(level) => Expr.Sort(level)
    case Constant(name, levels) => Expr.Const(name, levels)
    case Lit(literal) => Expr.Lit(literal)
    case Free(local) => Expr.FVar(local)
  }
}

/**
 * Code over the slots of a frame. Its compound cases mirror those of `Expr`; a variable, a leaf, a
 * capture or a shared subterm is a `Slot`, and `Share` binds the next slot to its value for its body.
 */
enum Code {
  case Slot(index: Int)
  case Application(function: Code, argument: Code)
  case Lambda(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Pi(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Let(name: Name, tpe: Code, value: Code, body: Abstraction)
  case Projection(structure: Name, field: Int, struct: Code)
  case Share(value: Code, body: Code)

  /** Whether the code reads `slot` of its frame, itself or through the captures of an abstraction. */
  private[term] def reads(slot: Int): Boolean = this match {
    case Slot(index) => index == slot
    case Application(function, argument) => function.reads(slot) || argument.reads(slot)
    case Lambda(_, domain, body, _) => domain.reads(slot) || body.captures.exists(_.reads(slot))
    case Pi(_, domain, body, _) => domain.reads(slot) || body.captures.exists(_.reads(slot))
    case Let(_, tpe, value, body) => tpe.reads(slot) || value.reads(slot) || body.captures.exists(_.reads(slot))
    case Projection(_, _, struct) => struct.reads(slot)
    case Share(value, body) => value.reads(slot) || body.reads(slot)
  }
}

/**
 * The body of a binder over its own frame: the slots of its captures, then its argument, then the
 * shares its code binds. `captures` are codes in the frame where the binder is closed, one for each
 * capture slot: a slot there, or the code of a subterm this abstraction alone reads.
 */
final class Abstraction(val captures: Vector[Code], val body: Code) {

  /** The slot of the argument in the abstraction's frame. */
  def argument: Int = captures.size

  /** Whether the body mentions the binder's variable. */
  lazy val mentionsArgument: Boolean = body.reads(argument)

  /**
   * The body under its binder, as a term with the binder's variable `#0`, its captures standing for
   * the closed terms `captured`.
   */
  def term(captured: Vector[Expr]): Expr = Program.Reading(TermAlgebra.terms).body(this, captured)

  /**
   * The structural hash of that term (`Expr.structuralHash`), its captures standing for terms with
   * the hashes `captured`, computed without building it.
   */
  def hash(captured: Vector[Long]): Long = Program.Reading(TermAlgebra.hashes).body(this, captured)
}
