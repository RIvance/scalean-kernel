package scalean.source.ndjson

import com.github.plokhotnyuk.jsoniter_scala.core.{JsonReader, JsonValueCodec, JsonWriter}
import com.github.plokhotnyuk.jsoniter_scala.macros.{CodecMakerConfig, JsonCodecMaker, named}

import scalean.kernel.environment.{DefinitionSafety, QuotientKind}
import scalean.kernel.term.BinderInfo

/**
 * One line of a lean4export export as JSON: an optional index and one optional field per record
 * kind. Field names follow the format; decoding rejects unexpected fields, except in the
 * informational metadata and in the payload of `mdata` annotations.
 */
final private[ndjson] case class ExportLine(
  meta: Option[MetadataWire] = None,
  @named("in") nameIndex: Option[Long] = None,
  str: Option[NameStringWire] = None,
  num: Option[NameNumberWire] = None,
  @named("il") levelIndex: Option[Long] = None,
  succ: Option[Long] = None,
  max: Option[(Long, Long)] = None,
  imax: Option[(Long, Long)] = None,
  param: Option[Long] = None,
  @named("ie") expressionIndex: Option[Long] = None,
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
  @named("def") definition: Option[DefinitionWire] = None,
  @named("thm") theorem: Option[TheoremWire] = None,
  opaque: Option[OpaqueWire] = None,
  quot: Option[QuotientWire] = None,
  inductive: Option[InductiveWire] = None
) {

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

final private[ndjson] case class MetadataWire(
  exporter: Option[ToolWire] = None,
  lean: Option[ToolWire] = None,
  format: FormatWire
)

final private[ndjson] case class ToolWire(name: Option[String] = None, version: Option[String] = None)

final private[ndjson] case class FormatWire(version: String)

final private[ndjson] case class NameStringWire(pre: Long, str: String)

final private[ndjson] case class NameNumberWire(pre: Long, i: BigInt)

final private[ndjson] case class ConstantWire(name: Long, us: Vector[Long])

final private[ndjson] case class ApplicationWire(fn: Long, arg: Long)

final private[ndjson] case class BinderWire(
  name: Long,
  @named("type") tpe: Long,
  body: Long,
  binderInfo: BinderInfoWire
)

final private[ndjson] case class LetWire(name: Long, @named("type") tpe: Long, value: Long, body: Long, nondep: Boolean)

final private[ndjson] case class ProjectionWire(typeName: Long, idx: Long, struct: Long)

/** An `mdata` annotation; its key-value payload has no meaning for checking and is skipped. */
final private[ndjson] case class AnnotationWire(expr: Long)

final private[ndjson] case class AxiomWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  isUnsafe: Boolean
)

final private[ndjson] case class DefinitionWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  value: Long,
  hints: HintsWire,
  safety: SafetyWire,
  all: Vector[Long]
)

final private[ndjson] case class TheoremWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  value: Long,
  all: Vector[Long]
)

final private[ndjson] case class OpaqueWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  value: Long,
  isUnsafe: Boolean,
  all: Vector[Long]
)

final private[ndjson] case class QuotientWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  kind: QuotientKindWire
)

final private[ndjson] case class InductiveWire(
  types: Vector[InductiveTypeWire],
  ctors: Vector[ConstructorWire],
  recs: Vector[RecursorWire]
)

final private[ndjson] case class InductiveTypeWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  numParams: Long,
  numIndices: Long,
  all: Vector[Long],
  ctors: Vector[Long],
  numNested: Long,
  isRec: Boolean,
  isUnsafe: Boolean,
  isReflexive: Boolean
)

final private[ndjson] case class ConstructorWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  induct: Long,
  cidx: Long,
  numParams: Long,
  numFields: Long,
  isUnsafe: Boolean
)

final private[ndjson] case class RecursorWire(
  name: Long,
  levelParams: Vector[Long],
  @named("type") tpe: Long,
  all: Vector[Long],
  numParams: Long,
  numIndices: Long,
  numMotives: Long,
  numMinors: Long,
  rules: Vector[RecursorRuleWire],
  k: Boolean,
  isUnsafe: Boolean
)

final private[ndjson] case class RecursorRuleWire(ctor: Long, nfields: Long, rhs: Long)

/** The hints of a definition: the strings `"opaque"` and `"abbrev"`, or `{"regular": height}`. */
private[ndjson] enum HintsWire {
  case Keyword(keyword: HintsKeyword)
  case Regular(height: Long)
}

private[ndjson] enum HintsKeyword {
  @named("opaque") case Opaque
  @named("abbrev") case Abbrev
}

final private[ndjson] case class RegularHintsWire(regular: Long)

private[ndjson] enum BinderInfoWire {
  @named("default") case Default
  @named("implicit") case Implicit
  @named("strictImplicit") case StrictImplicit
  @named("instImplicit") case InstanceImplicit

  def value: BinderInfo = this match {
    case Default => BinderInfo.Default
    case Implicit => BinderInfo.Implicit
    case StrictImplicit => BinderInfo.StrictImplicit
    case InstanceImplicit => BinderInfo.InstanceImplicit
  }
}

private[ndjson] enum SafetyWire {
  @named("safe") case Safe
  @named("unsafe") case Unsafe
  @named("partial") case Partial

  def value: DefinitionSafety = this match {
    case Safe => DefinitionSafety.Safe
    case Unsafe => DefinitionSafety.Unsafe
    case Partial => DefinitionSafety.Partial
  }
}

private[ndjson] enum QuotientKindWire {
  @named("type") case Type
  @named("ctor") case Constructor
  @named("lift") case Lift
  @named("ind") case Induction

  def value: QuotientKind = this match {
    case Type => QuotientKind.Type
    case Constructor => QuotientKind.Constructor
    case Lift => QuotientKind.Lift
    case Induction => QuotientKind.Induction
  }
}

private[ndjson] object ExportLine {
  given metadataCodec: JsonValueCodec[MetadataWire] = JsonCodecMaker.make(CodecMakerConfig)

  given annotationCodec: JsonValueCodec[AnnotationWire] = JsonCodecMaker.make(CodecMakerConfig)

  given keywordCodec: JsonValueCodec[HintsKeyword] = JsonCodecMaker.make(
    CodecMakerConfig.withDiscriminatorFieldName(None)
  )

  given binderInfoCodec: JsonValueCodec[BinderInfoWire] = JsonCodecMaker.make(
    CodecMakerConfig.withDiscriminatorFieldName(None)
  )

  given safetyCodec: JsonValueCodec[SafetyWire] = JsonCodecMaker.make(CodecMakerConfig.withDiscriminatorFieldName(None))

  given quotientKindCodec: JsonValueCodec[QuotientKindWire] = JsonCodecMaker.make(
    CodecMakerConfig.withDiscriminatorFieldName(None)
  )

  given regularHintsCodec: JsonValueCodec[RegularHintsWire] = JsonCodecMaker.make(
    CodecMakerConfig.withSkipUnexpectedFields(false)
  )

  /** Hints are a string or an object: the next token chooses which derived codec decodes them. */
  given hintsCodec: JsonValueCodec[HintsWire] = new JsonValueCodec[HintsWire] {
    val nullValue: HintsWire = null

    def decodeValue(in: JsonReader, default: HintsWire): HintsWire = {
      val isKeyword = in.isNextToken('"')
      in.rollbackToken()
      if isKeyword then HintsWire.Keyword(keywordCodec.decodeValue(in, keywordCodec.nullValue))
      else HintsWire.Regular(regularHintsCodec.decodeValue(in, regularHintsCodec.nullValue).regular)
    }

    def encodeValue(value: HintsWire, out: JsonWriter): Unit = value match {
      case HintsWire.Keyword(keyword) => keywordCodec.encodeValue(keyword, out)
      case HintsWire.Regular(height) => regularHintsCodec.encodeValue(RegularHintsWire(height), out)
    }
  }

  given lineCodec: JsonValueCodec[ExportLine] = JsonCodecMaker.make(CodecMakerConfig.withSkipUnexpectedFields(false))
}
