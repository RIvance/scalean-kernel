package scalean.source.ndjson

import upickle.core.Abort
import upickle.implicits.{allowUnknownKeys, key}

import scalean.kernel.environment.{DefinitionSafety, QuotientKind}
import scalean.kernel.term.BinderInfo
import scalean.source.ndjson.ExportJson.Reader

/**
 * How export lines are decoded: by uPickle's derived readers, which reject fields a record does not
 * have (except where a record says otherwise), and read numbers only from JSON integers, as the
 * format writes them, never from strings.
 */
private[ndjson] object ExportJson extends upickle.AttributeTagged {
  override def allowUnknownKeys: Boolean = false

  /** A reader of JSON integers, of any size, as `of` makes them. */
  final private class Integers[T](of: BigInt => Option[T]) extends SimpleReader[T] {
    override def expectedMsg: String = "expected an integer"

    override def visitInt32(value: Int, index: Int): T = number(BigInt(value))

    override def visitInt64(value: Long, index: Int): T = number(BigInt(value))

    override def visitUInt64(value: Long, index: Int): T = number(BigInt(java.lang.Long.toUnsignedString(value)))

    override def visitFloat64StringParts(digits: CharSequence, decIndex: Int, expIndex: Int, index: Int): T = {
      if decIndex == -1 && expIndex == -1 then number(BigInt(digits.toString)) else throw Abort(expectedMsg)
    }

    private def number(value: BigInt): T = of(value).getOrElse(throw Abort(s"$value is out of range"))
  }

  implicit override val LongReader: Reader[Long] = Integers(value => Option.when(value.isValidLong)(value.toLong))

  implicit override val BigIntReader: Reader[BigInt] = Integers(Some(_))
}

/**
 * One line of a lean4export export as JSON: an optional index and one optional field per record
 * kind. Field names follow the format; decoding rejects unexpected fields, except in the
 * informational metadata and in the payload of `mdata` annotations.
 */
final private[ndjson] case class ExportLine(
  meta: Option[MetadataWire] = None,
  @key("in") nameIndex: Option[Long] = None,
  str: Option[NameStringWire] = None,
  num: Option[NameNumberWire] = None,
  @key("il") levelIndex: Option[Long] = None,
  succ: Option[Long] = None,
  max: Option[(Long, Long)] = None,
  imax: Option[(Long, Long)] = None,
  param: Option[Long] = None,
  @key("ie") expressionIndex: Option[Long] = None,
  bvar: Option[Long] = None,
  sort: Option[Long] = None,
  const: Option[ConstantWire] = None,
  app: Option[ApplicationWire] = None,
  lam: Option[BinderWire] = None,
  forallE: Option[BinderWire] = None,
  letE: Option[LetWire] = None,
  proj: Option[ProjectionWire] = None,
  natVal: Option[String] = None,
  strVal: Option[String] = None,
  mdata: Option[AnnotationWire] = None,
  axiom: Option[AxiomWire] = None,
  @key("def") definition: Option[DefinitionWire] = None,
  @key("thm") theorem: Option[TheoremWire] = None,
  opaque: Option[OpaqueWire] = None,
  quot: Option[QuotientWire] = None,
  inductive: Option[InductiveWire] = None
) derives Reader {

  /** The payloads present in the line; a well-formed line has exactly one. */
  def payloads: List[Payload] = List(
    meta.map(Payload.Metadata(_)),
    str.map(wire => Payload.NameEntry(NamePayload.Str(wire))),
    num.map(wire => Payload.NameEntry(NamePayload.Num(wire))),
    succ.map(predecessor => Payload.LevelEntry(LevelPayload.Succ(predecessor))),
    max.map(operands => Payload.LevelEntry(LevelPayload.Max(operands))),
    imax.map(operands => Payload.LevelEntry(LevelPayload.IMax(operands))),
    param.map(name => Payload.LevelEntry(LevelPayload.Param(name))),
    bvar.map(index => Payload.ExpressionEntry(ExpressionPayload.BoundVariable(index))),
    sort.map(level => Payload.ExpressionEntry(ExpressionPayload.Sort(level))),
    const.map(wire => Payload.ExpressionEntry(ExpressionPayload.Constant(wire))),
    app.map(wire => Payload.ExpressionEntry(ExpressionPayload.Application(wire))),
    lam.map(wire => Payload.ExpressionEntry(ExpressionPayload.Lambda(wire))),
    forallE.map(wire => Payload.ExpressionEntry(ExpressionPayload.Pi(wire))),
    letE.map(wire => Payload.ExpressionEntry(ExpressionPayload.Let(wire))),
    proj.map(wire => Payload.ExpressionEntry(ExpressionPayload.Projection(wire))),
    natVal.map(digits => Payload.ExpressionEntry(ExpressionPayload.NatLiteral(digits))),
    strVal.map(text => Payload.ExpressionEntry(ExpressionPayload.StringLiteral(text))),
    mdata.map(wire => Payload.ExpressionEntry(ExpressionPayload.Annotation(wire))),
    axiom.map(wire => Payload.Declaration(DeclarationPayload.Axiom(wire))),
    definition.map(wire => Payload.Declaration(DeclarationPayload.Definition(wire))),
    theorem.map(wire => Payload.Declaration(DeclarationPayload.Theorem(wire))),
    opaque.map(wire => Payload.Declaration(DeclarationPayload.Opaque(wire))),
    quot.map(wire => Payload.Declaration(DeclarationPayload.Quotient(wire))),
    inductive.map(wire => Payload.Declaration(DeclarationPayload.Inductive(wire)))
  ).flatten

  /** The index fields present in the line, with the table each indexes. */
  def indices: List[(TableKind, Long)] = List(
    nameIndex.map(TableKind.Name -> _),
    levelIndex.map(TableKind.Level -> _),
    expressionIndex.map(TableKind.Expression -> _)
  ).flatten
}

/** The payload of one line, as decoded from JSON: the metadata, an entry of one of the tables, or a declaration. */
private[ndjson] enum Payload {
  case Metadata(wire: MetadataWire)
  case NameEntry(payload: NamePayload)
  case LevelEntry(payload: LevelPayload)
  case ExpressionEntry(payload: ExpressionPayload)
  case Declaration(payload: DeclarationPayload)

  /** The key of the payload in the format, for diagnostics. */
  def key: String = this match {
    case Metadata(_) => "meta"
    case NameEntry(payload) => payload.key
    case LevelEntry(payload) => payload.key
    case ExpressionEntry(payload) => payload.key
    case Declaration(payload) => payload.key
  }
}

/** An entry of the name table, with its key in the format. */
private[ndjson] enum NamePayload(val key: String) {
  case Str(wire: NameStringWire) extends NamePayload("str")
  case Num(wire: NameNumberWire) extends NamePayload("num")
}

/** An entry of the level table, with its key in the format. */
private[ndjson] enum LevelPayload(val key: String) {
  case Succ(predecessor: Long) extends LevelPayload("succ")
  case Max(operands: (Long, Long)) extends LevelPayload("max")
  case IMax(operands: (Long, Long)) extends LevelPayload("imax")
  case Param(name: Long) extends LevelPayload("param")
}

/** An entry of the expression table, with its key in the format. */
private[ndjson] enum ExpressionPayload(val key: String) {
  case BoundVariable(index: Long) extends ExpressionPayload("bvar")
  case Sort(level: Long) extends ExpressionPayload("sort")
  case Constant(wire: ConstantWire) extends ExpressionPayload("const")
  case Application(wire: ApplicationWire) extends ExpressionPayload("app")
  case Lambda(wire: BinderWire) extends ExpressionPayload("lam")
  case Pi(wire: BinderWire) extends ExpressionPayload("forallE")
  case Let(wire: LetWire) extends ExpressionPayload("letE")
  case Projection(wire: ProjectionWire) extends ExpressionPayload("proj")
  case NatLiteral(digits: String) extends ExpressionPayload("natVal")
  case StringLiteral(text: String) extends ExpressionPayload("strVal")
  case Annotation(wire: AnnotationWire) extends ExpressionPayload("mdata")
}

/** A declaration, with its key in the format. */
private[ndjson] enum DeclarationPayload(val key: String) {
  case Axiom(wire: AxiomWire) extends DeclarationPayload("axiom")
  case Definition(wire: DefinitionWire) extends DeclarationPayload("def")
  case Theorem(wire: TheoremWire) extends DeclarationPayload("thm")
  case Opaque(wire: OpaqueWire) extends DeclarationPayload("opaque")
  case Quotient(wire: QuotientWire) extends DeclarationPayload("quot")
  case Inductive(wire: InductiveWire) extends DeclarationPayload("inductive")
}

/** The export's metadata, which is informational: fields it does not name are skipped. */
@allowUnknownKeys(true)
final private[ndjson] case class MetadataWire(
  exporter: Option[ToolWire] = None,
  lean: Option[ToolWire] = None,
  format: FormatWire
) derives Reader

@allowUnknownKeys(true)
final private[ndjson] case class ToolWire(name: Option[String] = None, version: Option[String] = None) derives Reader

@allowUnknownKeys(true)
final private[ndjson] case class FormatWire(version: String) derives Reader

final private[ndjson] case class NameStringWire(pre: Long, str: String) derives Reader

final private[ndjson] case class NameNumberWire(pre: Long, i: BigInt) derives Reader

final private[ndjson] case class ConstantWire(name: Long, us: Vector[Long]) derives Reader

final private[ndjson] case class ApplicationWire(fn: Long, arg: Long) derives Reader

final private[ndjson] case class BinderWire(
  name: Long,
  @key("type") tpe: Long,
  body: Long,
  binderInfo: BinderInfoWire
) derives Reader

final private[ndjson] case class LetWire(name: Long, @key("type") tpe: Long, value: Long, body: Long, nondep: Boolean)
  derives Reader

final private[ndjson] case class ProjectionWire(typeName: Long, idx: Long, struct: Long) derives Reader

/** An `mdata` annotation; its key-value payload has no meaning for checking and is skipped. */
@allowUnknownKeys(true)
final private[ndjson] case class AnnotationWire(expr: Long) derives Reader

final private[ndjson] case class AxiomWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  isUnsafe: Boolean
) derives Reader

final private[ndjson] case class DefinitionWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  value: Long,
  hints: HintsWire,
  safety: SafetyWire,
  all: Vector[Long]
) derives Reader

final private[ndjson] case class TheoremWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  value: Long,
  all: Vector[Long]
) derives Reader

final private[ndjson] case class OpaqueWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  value: Long,
  isUnsafe: Boolean,
  all: Vector[Long]
) derives Reader

final private[ndjson] case class QuotientWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  kind: QuotientKindWire
) derives Reader

final private[ndjson] case class InductiveWire(
  types: Vector[InductiveTypeWire],
  ctors: Vector[ConstructorWire],
  recs: Vector[RecursorWire]
) derives Reader

final private[ndjson] case class InductiveTypeWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  numParams: Long,
  numIndices: Long,
  all: Vector[Long],
  ctors: Vector[Long],
  numNested: Long,
  isRec: Boolean,
  isUnsafe: Boolean,
  isReflexive: Boolean
) derives Reader

final private[ndjson] case class ConstructorWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  induct: Long,
  cidx: Long,
  numParams: Long,
  numFields: Long,
  isUnsafe: Boolean
) derives Reader

final private[ndjson] case class RecursorWire(
  name: Long,
  levelParams: Vector[Long],
  @key("type") tpe: Long,
  all: Vector[Long],
  numParams: Long,
  numIndices: Long,
  numMotives: Long,
  numMinors: Long,
  rules: Vector[RecursorRuleWire],
  k: Boolean,
  isUnsafe: Boolean
) derives Reader

final private[ndjson] case class RecursorRuleWire(ctor: Long, nfields: Long, rhs: Long) derives Reader

/** The hints of a definition: the strings `"opaque"` and `"abbrev"`, or `{"regular": height}`. */
private[ndjson] enum HintsWire {
  case Keyword(keyword: HintsKeyword)
  case Regular(height: Long)
}

private[ndjson] object HintsWire {

  /** Hints are a string or an object: the kind of JSON value chooses which derived reader decodes them. */
  given Reader[HintsWire] = new ExportJson.SimpleReader[HintsWire] {
    override def expectedMsg: String = "expected a hint keyword or an object with a regular height"

    override def visitString(text: CharSequence, index: Int): HintsWire = {
      HintsWire.Keyword(summon[Reader[HintsKeyword]].visitString(text, index))
    }

    override def visitObject(length: Int, jsonableKeys: Boolean, index: Int) = {
      summon[Reader[RegularHintsWire]].map(hints => HintsWire.Regular(hints.regular)).visitObject(
        length,
        jsonableKeys,
        index
      )
    }
  }
}

private[ndjson] enum HintsKeyword derives Reader {
  @key("opaque") case Opaque
  @key("abbrev") case Abbrev
}

final private[ndjson] case class RegularHintsWire(regular: Long) derives Reader

private[ndjson] enum BinderInfoWire derives Reader {
  @key("default") case Default
  @key("implicit") case Implicit
  @key("strictImplicit") case StrictImplicit
  @key("instImplicit") case InstanceImplicit

  def value: BinderInfo = this match {
    case Default => BinderInfo.Default
    case Implicit => BinderInfo.Implicit
    case StrictImplicit => BinderInfo.StrictImplicit
    case InstanceImplicit => BinderInfo.InstanceImplicit
  }
}

private[ndjson] enum SafetyWire derives Reader {
  @key("safe") case Safe
  @key("unsafe") case Unsafe
  @key("partial") case Partial

  def value: DefinitionSafety = this match {
    case Safe => DefinitionSafety.Safe
    case Unsafe => DefinitionSafety.Unsafe
    case Partial => DefinitionSafety.Partial
  }
}

private[ndjson] enum QuotientKindWire derives Reader {
  @key("type") case Type
  @key("ctor") case Constructor
  @key("lift") case Lift
  @key("ind") case Induction

  def value: QuotientKind = this match {
    case Type => QuotientKind.Type
    case Constructor => QuotientKind.Constructor
    case Lift => QuotientKind.Lift
    case Induction => QuotientKind.Induction
  }
}
