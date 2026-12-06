package scalean.kernel.term

import scala.util.hashing.MurmurHash3

import scalean.util.Memo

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

  /**
   * What a slot holds while code is read back, relative to where its frame's code starts: a closed
   * term, a binder's variable, or code in a frame. Entries are values, equal when they stand for
   * the same term at every depth, so that frames with equal entries can be one frame.
   */
  private enum Entry[A] {
    case Closed(term: A)

    /** The variable that is `#index` where the frame's code starts. */
    case Variable(index: Int)

    /** The code at `place`, whose frame's code starts `offset` binders outside this frame's. */
    case Term(place: Place[A], offset: Int)

    /** The entry as seen from a frame whose code starts `binders` binders further in. */
    def under(binders: Int): Entry[A] = this match {
      case Closed(_) => this
      case Variable(index) => Variable(index + binders)
      case Term(place, offset) => Term(place, offset + binders)
    }

    /** The hash of an entry from its parts' own hashes, without visiting a term. */
    override def hashCode: Int = this match {
      case Closed(term) => term.##
      case Variable(index) => index
      case Term(place, offset) => 31 * place.hashCode + offset
    }
  }

  /**
   * Code in a frame, compared by the identity of both. Its hash is computed when it is made, so an
   * entry seen from other frames is compared and hashed without looking at the code or the frame.
   */
  final private class Place[A](val code: Code, val frame: Vector[Entry[A]]) {
    override val hashCode: Int = (System.identityHashCode(code), System.identityHashCode(frame)).##

    override def equals(other: Any): Boolean = other match {
      case that: Place[?] => (code eq that.code) && (frame eq that.frame)
      case _ => false
    }
  }

  /**
   * An abstraction and its captures as its body sees them, which determine the frame of its body.
   * Its hash is computed when it is made, once for all the captures.
   */
  final private class Entering[A](val abstraction: Abstraction, val captured: Vector[Entry[A]]) {
    override val hashCode: Int = MurmurHash3.orderedHash(captured, System.identityHashCode(abstraction))

    override def equals(other: Any): Boolean = other match {
      case that: Entering[?] => (abstraction eq that.abstraction) && captured == that.captured
      case _ => false
    }
  }

  /**
   * One reading of code back into the term it stands for, built by `algebra`: as a term, or as its
   * structural hash. Code is read at a depth, the binders between the place read and the start of
   * its frame's code; a slot is read where it is used, so its bound variables are de Bruijn indices
   * there. A frame's entries are relative to the start of its code, so one frame serves its code
   * wherever it is entered with the same captures, and what the code reads at a depth depends on
   * nothing else. The tables remember each frame and the term of each slot at each depth, so that a
   * slot used repeatedly at one depth is read once, and nothing is read at a depth where it is not
   * used.
   */
  final private[term] class Reading[A](algebra: TermAlgebra[A]) {
    private val terms = Memo[(Place[A], Int), A]()

    /**
     * The frames this reading makes, by what determines their entries: a frame and the value of a
     * share bound in it, or an abstraction and its captures as its body sees them. Code read again
     * in a frame binds the same entries and finds their terms in `terms`, and a binder entered at
     * depths that shift its captures alike is one frame. Otherwise the shares in a slot read at two
     * depths would each be read twice, and a binder entered at several depths from each entry into
     * the binder around it once per path: both exponentially often when nested.
     */
    private val shared = Memo[Place[A], Vector[Entry[A]]]()
    private val entered = Memo[Entering[A], Vector[Entry[A]]]()

    /** The term of a program whose leaves stand for the closed terms `leaves`. */
    def root(program: Program, leaves: Vector[A]): A = read(program.body, leaves.map(Entry.Closed(_)), 0)

    /** The body of `abstraction` under its binder, its captures standing for the closed terms `captured`. */
    def body(abstraction: Abstraction, captured: Vector[A]): A = {
      read(abstraction.body, captured.map(Entry.Closed(_)) :+ Entry.Variable(0), 0)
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
        val place = Place(value, frame)
        read(body, shared(place)(frame :+ Entry.Term(place, 0)), depth)
      }
    }

    /** The body of an abstraction closed in `frame` at `depth`, under one more binder. */
    private def inside(abstraction: Abstraction, frame: Vector[Entry[A]], depth: Int): A = {
      val binders = depth + 1
      val captured = abstraction.captures.map {
        case Code.Slot(index) => frame(index).under(binders)
        case capture => Entry.Term(Place(capture, frame), binders)
      }
      read(abstraction.body, entered(Entering(abstraction, captured))(captured :+ Entry.Variable(0)), 0)
    }

    private def at(entry: Entry[A], depth: Int): A = entry match {
      case Entry.Closed(term) => term
      case Entry.Variable(index) => algebra.boundVariable(depth + index)
      case Entry.Term(place, offset) => {
        terms((place, depth + offset))(read(place.code, place.frame, depth + offset))
      }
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
