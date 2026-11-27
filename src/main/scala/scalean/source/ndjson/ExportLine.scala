package scalean.source.ndjson

import com.github.plokhotnyuk.jsoniter_scala.core.{JsonReader, JsonValueCodec, JsonWriter}
import com.github.plokhotnyuk.jsoniter_scala.macros.{CodecMakerConfig, JsonCodecMaker, named}

import scalean.kernel.environment.{DefinitionSafety, QuotientKind}
import scalean.kernel.term.BinderInfo
import scalean.source.TableKind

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
    str.map(Payload.NameString(_)),
    num.map(Payload.NameNumber(_)),
    succ.map(Payload.LevelSucc(_)),
    max.map(Payload.LevelMax(_)),
    imax.map(Payload.LevelIMax(_)),
    param.map(Payload.LevelParam(_)),
    bvar.map(Payload.BoundVariable(_)),
    sort.map(Payload.Sort(_)),
    const.map(Payload.Constant(_)),
    app.map(Payload.Application(_)),
    lam.map(Payload.Lambda(_)),
    forallE.map(Payload.Pi(_)),
    letE.map(Payload.Let(_)),
    proj.map(Payload.Projection(_)),
    natVal.map(Payload.NatLiteral(_)),
    strVal.map(Payload.StringLiteral(_)),
    mdata.map(Payload.Annotation(_)),
    axiom.map(Payload.Axiom(_)),
    definition.map(Payload.Definition(_)),
    theorem.map(Payload.Theorem(_)),
    opaque.map(Payload.Opaque(_)),
    quot.map(Payload.Quotient(_)),
    inductive.map(Payload.Inductive(_))
  ).flatten

  /** The index fields present in the line, with the table each indexes. */
  def indices: List[(TableKind, Long)] = List(
    nameIndex.map(TableKind.Name -> _),
    levelIndex.map(TableKind.Level -> _),
    expressionIndex.map(TableKind.Expression -> _)
  ).flatten
}

/** The payload of one line, as decoded from JSON. */
private[ndjson] enum Payload {
  case Metadata(wire: MetadataWire)
  case NameString(wire: NameStringWire)
  case NameNumber(wire: NameNumberWire)
  case LevelSucc(predecessor: Long)
  case LevelMax(operands: (Long, Long))
  case LevelIMax(operands: (Long, Long))
  case LevelParam(name: Long)
  case BoundVariable(index: Long)
  case Sort(level: Long)
  case Constant(wire: ConstantWire)
  case Application(wire: ApplicationWire)
  case Lambda(wire: BinderWire)
  case Pi(wire: BinderWire)
  case Let(wire: LetWire)
  case Projection(wire: ProjectionWire)
  case NatLiteral(digits: String)
  case StringLiteral(text: String)
  case Annotation(wire: AnnotationWire)
  case Axiom(wire: AxiomWire)
  case Definition(wire: DefinitionWire)
  case Theorem(wire: TheoremWire)
  case Opaque(wire: OpaqueWire)
  case Quotient(wire: QuotientWire)
  case Inductive(wire: InductiveWire)

  /** The table whose index the payload defines, if it defines one. */
  def table: Option[TableKind] = this match {
    case NameString(_) | NameNumber(_) => Some(TableKind.Name)
    case LevelSucc(_) | LevelMax(_) | LevelIMax(_) | LevelParam(_) => Some(TableKind.Level)
    case BoundVariable(_) | Sort(_) | Constant(_) | Application(_) | Lambda(_) | Pi(_) | Let(_) | Projection(_) |
    NatLiteral(_) | StringLiteral(_) | Annotation(_) => {
      Some(TableKind.Expression)
    }
    case Metadata(_) | Axiom(_) | Definition(_) | Theorem(_) | Opaque(_) | Quotient(_) | Inductive(_) => None
  }

  /** The key of the payload in the format, for diagnostics. */
  def key: String = this match {
    case Metadata(_) => "meta"
    case NameString(_) => "str"
    case NameNumber(_) => "num"
    case LevelSucc(_) => "succ"
    case LevelMax(_) => "max"
    case LevelIMax(_) => "imax"
    case LevelParam(_) => "param"
    case BoundVariable(_) => "bvar"
    case Sort(_) => "sort"
    case Constant(_) => "const"
    case Application(_) => "app"
    case Lambda(_) => "lam"
    case Pi(_) => "forallE"
    case Let(_) => "letE"
    case Projection(_) => "proj"
    case NatLiteral(_) => "natVal"
    case StringLiteral(_) => "strVal"
    case Annotation(_) => "mdata"
    case Axiom(_) => "axiom"
    case Definition(_) => "def"
    case Theorem(_) => "thm"
    case Opaque(_) => "opaque"
    case Quotient(_) => "quot"
    case Inductive(_) => "inductive"
  }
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
