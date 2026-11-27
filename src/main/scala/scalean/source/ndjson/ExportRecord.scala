package scalean.source.ndjson

import scalean.kernel.environment.{DefinitionSafety, QuotientKind, ReducibilityHints}
import scalean.kernel.term.{BinderInfo, Natural}
import scalean.source.SourceError
import scalean.util.Result

/** A name defined by a string or numeric segment appended to an earlier name. */
private[ndjson] enum NameSpec {
  case Str(prefix: Long, segment: String)
  case Num(prefix: Long, segment: Natural)
}

/** A universe level defined in terms of earlier levels and names. */
private[ndjson] enum LevelSpec {
  case Succ(predecessor: Long)
  case Max(left: Long, right: Long)
  case IMax(left: Long, right: Long)
  case Param(name: Long)
}

/** An expression defined in terms of earlier names, levels and expressions. */
private[ndjson] enum ExprSpec {
  case BVar(index: Int)
  case Sort(level: Long)
  case Const(name: Long, levels: Vector[Long])
  case App(function: Long, argument: Long)
  case Lambda(name: Long, domain: Long, body: Long, info: BinderInfo)
  case Pi(name: Long, domain: Long, body: Long, info: BinderInfo)
  case Let(name: Long, tpe: Long, value: Long, body: Long)
  case Projection(structureName: Long, fieldIndex: Int, struct: Long)
  case NatLiteral(value: Natural)
  case StringLiteral(value: String)
  case Annotated(expression: Long)
}

final private[ndjson] case class ConstantSignature(name: Long, levelParams: Vector[Long], tpe: Long)

final private[ndjson] case class InductiveTypeRecord(
  signature: ConstantSignature,
  parameterCount: Int,
  indexCount: Int,
  all: Vector[Long],
  constructors: Vector[Long],
  nestedCount: Int,
  isRecursive: Boolean,
  isUnsafe: Boolean,
  isReflexive: Boolean
)

final private[ndjson] case class ConstructorRecord(
  signature: ConstantSignature,
  inductive: Long,
  index: Int,
  parameterCount: Int,
  fieldCount: Int,
  isUnsafe: Boolean
)

final private[ndjson] case class RecursorRuleRecord(constructor: Long, fieldCount: Int, rhs: Long)

final private[ndjson] case class RecursorRecord(
  signature: ConstantSignature,
  all: Vector[Long],
  parameterCount: Int,
  indexCount: Int,
  motiveCount: Int,
  minorCount: Int,
  rules: Vector[RecursorRuleRecord],
  isK: Boolean,
  isUnsafe: Boolean
)

/** A record whose shape has been validated; references are still indices into the tables. */
private[ndjson] enum ExportRecord {
  case Metadata(formatVersion: String, producer: Option[String], leanVersion: Option[String])
  case Entry(entry: TableEntry)
  case Declaration(declaration: DeclarationRecord)
}

/** The definition of one index of one table. */
private[ndjson] enum TableEntry {
  case Name(index: Long, spec: NameSpec)
  case Level(index: Long, spec: LevelSpec)
  case Expression(index: Long, spec: ExprSpec)
}

private[ndjson] enum DeclarationRecord {
  case Axiom(signature: ConstantSignature, isUnsafe: Boolean)
  case Definition(
    signature: ConstantSignature,
    value: Long,
    hints: ReducibilityHints,
    safety: DefinitionSafety,
    all: Vector[Long]
  )
  case Theorem(signature: ConstantSignature, value: Long, all: Vector[Long])
  case Opaque(signature: ConstantSignature, value: Long, isUnsafe: Boolean, all: Vector[Long])
  case Quotient(signature: ConstantSignature, kind: QuotientKind)
  case Inductive(
    types: Vector[InductiveTypeRecord],
    constructors: Vector[ConstructorRecord],
    recursors: Vector[RecursorRecord]
  )
}

/** Validation of one decoded line: one payload, its index, and fields within their domains. */
final private[ndjson] class RecordValidation(line: Long) {
  def validate(exportLine: ExportLine): Checked[ExportRecord] = exportLine.payloads match {
    case Nil => invalidRecord(RecordProblem.MissingKind)
    case List(payload) => {
      (payload, exportLine.indices) match {
        case (Payload.Metadata(wire), Nil) => Result.Ok(metadata(wire))
        case (Payload.Declaration(declaration), Nil) => declarationRecord(declaration).map(ExportRecord.Declaration(_))
        case (Payload.NameEntry(name), List((TableKind.Name, index))) =>
          entry(index, payload)(nameSpec(name))(TableEntry.Name(_, _))
        case (Payload.LevelEntry(level), List((TableKind.Level, index))) =>
          entry(index, payload)(levelSpec(level))(TableEntry.Level(_, _))
        case (Payload.ExpressionEntry(expression), List((TableKind.Expression, index))) => {
          entry(index, payload)(expressionSpec(expression))(TableEntry.Expression(_, _))
        }
        case (Payload.Metadata(_) | Payload.Declaration(_), _) =>
          invalidRecord(RecordProblem.UnexpectedIndex(payload.key))
        case (_, Nil) => invalidRecord(RecordProblem.MissingIndex(payload.key))
        case _ => invalidRecord(RecordProblem.UnexpectedIndex(payload.key))
      }
    }
    case several => invalidRecord(RecordProblem.SeveralKinds(several.map(_.key)))
  }

  private def metadata(wire: MetadataWire): ExportRecord = {
    ExportRecord.Metadata(wire.format.version, wire.exporter.flatMap(_.name), wire.lean.flatMap(_.version))
  }

  private def entry[S](
    rawIndex: Long,
    payload: Payload
  )(spec: Checked[S])(make: (Long, S) => TableEntry): Checked[ExportRecord] = {
    for {
      index <- reference(rawIndex, payload.key)
      value <- spec
    } yield ExportRecord.Entry(make(index, value))
  }

  private def nameSpec(payload: NamePayload): Checked[NameSpec] = payload match {
    case NamePayload.Str(wire) => reference(wire.pre, "pre").map(NameSpec.Str(_, wire.str))
    case NamePayload.Num(wire) => {
      for {
        prefix <- reference(wire.pre, "pre")
        segment <- natural(wire.i, "i")
      } yield NameSpec.Num(prefix, segment)
    }
  }

  private def levelSpec(payload: LevelPayload): Checked[LevelSpec] = payload match {
    case LevelPayload.Succ(predecessor) => reference(predecessor, "succ").map(LevelSpec.Succ(_))
    case LevelPayload.Max(operands) => pair(operands, "max").map(LevelSpec.Max(_, _))
    case LevelPayload.IMax(operands) => pair(operands, "imax").map(LevelSpec.IMax(_, _))
    case LevelPayload.Param(name) => reference(name, "param").map(LevelSpec.Param(_))
  }

  private def expressionSpec(payload: ExpressionPayload): Checked[ExprSpec] = payload match {
    case ExpressionPayload.BoundVariable(bvar) => count(bvar, "bvar").map(ExprSpec.BVar(_))
    case ExpressionPayload.Sort(level) => reference(level, "sort").map(ExprSpec.Sort(_))
    case ExpressionPayload.Constant(wire) => {
      for {
        name <- reference(wire.name, "name")
        levels <- references(wire.us, "us")
      } yield ExprSpec.Const(name, levels)
    }
    case ExpressionPayload.Application(wire) => {
      for {
        function <- reference(wire.fn, "fn")
        argument <- reference(wire.arg, "arg")
      } yield ExprSpec.App(function, argument)
    }
    case ExpressionPayload.Lambda(wire) =>
      binder(wire).map((name, domain, body, info) => ExprSpec.Lambda(name, domain, body, info))
    case ExpressionPayload.Pi(wire) =>
      binder(wire).map((name, domain, body, info) => ExprSpec.Pi(name, domain, body, info))
    case ExpressionPayload.Let(wire) => {
      for {
        name <- reference(wire.name, "name")
        tpe <- reference(wire.tpe, "type")
        value <- reference(wire.value, "value")
        body <- reference(wire.body, "body")
      } yield ExprSpec.Let(name, tpe, value, body)
    }
    case ExpressionPayload.Projection(wire) => {
      for {
        structureName <- reference(wire.typeName, "typeName")
        fieldIndex <- count(wire.idx, "idx")
        struct <- reference(wire.struct, "struct")
      } yield ExprSpec.Projection(structureName, fieldIndex, struct)
    }
    case ExpressionPayload.NatLiteral(digits) => {
      Result.fromOption(
        Natural.fromDecimal(digits),
        recordProblem(RecordProblem.InvalidNumeral(digits))
      ).map(ExprSpec.NatLiteral(_))
    }
    case ExpressionPayload.StringLiteral(text) => Result.Ok(ExprSpec.StringLiteral(text))
    case ExpressionPayload.Annotation(wire) => reference(wire.expr, "expr").map(ExprSpec.Annotated(_))
  }

  private def declarationRecord(payload: DeclarationPayload): Checked[DeclarationRecord] = payload match {
    case DeclarationPayload.Axiom(wire) =>
      signature(wire.name, wire.levelParams, wire.tpe).map(DeclarationRecord.Axiom(_, wire.isUnsafe))
    case DeclarationPayload.Definition(wire) => {
      for {
        constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        hints <- reducibilityHints(wire.hints)
        safety = wire.safety.value
        all <- references(wire.all, "all")
      } yield DeclarationRecord.Definition(constantSignature, value, hints, safety, all)
    }
    case DeclarationPayload.Theorem(wire) => {
      for {
        constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        all <- references(wire.all, "all")
      } yield DeclarationRecord.Theorem(constantSignature, value, all)
    }
    case DeclarationPayload.Opaque(wire) => {
      for {
        constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        all <- references(wire.all, "all")
      } yield DeclarationRecord.Opaque(constantSignature, value, wire.isUnsafe, all)
    }
    case DeclarationPayload.Quotient(wire) => {
      for {
        constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
      } yield DeclarationRecord.Quotient(constantSignature, wire.kind.value)
    }
    case DeclarationPayload.Inductive(wire) => {
      for {
        types <- Result.traverse(wire.types)(inductiveType)
        constructors <- Result.traverse(wire.ctors)(constructor)
        recursors <- Result.traverse(wire.recs)(recursor)
      } yield DeclarationRecord.Inductive(types, constructors, recursors)
    }
  }

  private def inductiveType(wire: InductiveTypeWire): Checked[InductiveTypeRecord] = {
    for {
      constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
      parameterCount <- count(wire.numParams, "numParams")
      indexCount <- count(wire.numIndices, "numIndices")
      all <- references(wire.all, "all")
      constructors <- references(wire.ctors, "ctors")
      nestedCount <- count(wire.numNested, "numNested")
    } yield InductiveTypeRecord(
      constantSignature,
      parameterCount,
      indexCount,
      all,
      constructors,
      nestedCount,
      wire.isRec,
      wire.isUnsafe,
      wire.isReflexive
    )
  }

  private def constructor(wire: ConstructorWire): Checked[ConstructorRecord] = {
    for {
      constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
      inductive <- reference(wire.induct, "induct")
      index <- count(wire.cidx, "cidx")
      parameterCount <- count(wire.numParams, "numParams")
      fieldCount <- count(wire.numFields, "numFields")
    } yield ConstructorRecord(constantSignature, inductive, index, parameterCount, fieldCount, wire.isUnsafe)
  }

  private def recursor(wire: RecursorWire): Checked[RecursorRecord] = {
    for {
      constantSignature <- signature(wire.name, wire.levelParams, wire.tpe)
      all <- references(wire.all, "all")
      parameterCount <- count(wire.numParams, "numParams")
      indexCount <- count(wire.numIndices, "numIndices")
      motiveCount <- count(wire.numMotives, "numMotives")
      minorCount <- count(wire.numMinors, "numMinors")
      rules <- Result.traverse(wire.rules)(recursorRule)
    } yield RecursorRecord(
      constantSignature,
      all,
      parameterCount,
      indexCount,
      motiveCount,
      minorCount,
      rules,
      wire.k,
      wire.isUnsafe
    )
  }

  private def recursorRule(wire: RecursorRuleWire): Checked[RecursorRuleRecord] = {
    for {
      constructor <- reference(wire.ctor, "ctor")
      fieldCount <- count(wire.nfields, "nfields")
      rhs <- reference(wire.rhs, "rhs")
    } yield RecursorRuleRecord(constructor, fieldCount, rhs)
  }

  private def signature(name: Long, levelParams: Vector[Long], tpe: Long): Checked[ConstantSignature] = {
    for {
      nameIndex <- reference(name, "name")
      parameters <- references(levelParams, "levelParams")
      typeIndex <- reference(tpe, "type")
    } yield ConstantSignature(nameIndex, parameters, typeIndex)
  }

  private def binder(wire: BinderWire): Checked[(Long, Long, Long, BinderInfo)] = {
    for {
      name <- reference(wire.name, "name")
      domain <- reference(wire.tpe, "type")
      body <- reference(wire.body, "body")
    } yield (name, domain, body, wire.binderInfo.value)
  }

  private def reducibilityHints(wire: HintsWire): Checked[ReducibilityHints] = wire match {
    case HintsWire.Keyword(HintsKeyword.Opaque) => Result.Ok(ReducibilityHints.Opaque)
    case HintsWire.Keyword(HintsKeyword.Abbrev) => Result.Ok(ReducibilityHints.Abbrev)
    case HintsWire.Regular(height) => count(height, "regular").map(ReducibilityHints.Regular(_))
  }

  private def pair(operands: (Long, Long), field: String): Checked[(Long, Long)] = {
    for {
      left <- reference(operands._1, field)
      right <- reference(operands._2, field)
    } yield (left, right)
  }

  private def references(values: Vector[Long], field: String): Checked[Vector[Long]] = {
    Result.traverse(values)(reference(_, field))
  }

  /** Indices are natural numbers. */
  private def reference(value: Long, field: String): Checked[Long] = {
    if value >= 0 then Result.Ok(value) else invalidRecord(RecordProblem.OutOfRange(field, BigInt(value)))
  }

  /** Counts, positions and heights are natural numbers that the kernel represents as `Int`. */
  private def count(value: Long, field: String): Checked[Int] = {
    if value >= 0 && value.isValidInt then Result.Ok(value.toInt)
    else invalidRecord(RecordProblem.OutOfRange(field, BigInt(value)))
  }

  private def natural(value: BigInt, field: String): Checked[Natural] = {
    Result.fromOption(Natural.from(value), recordProblem(RecordProblem.OutOfRange(field, value)))
  }

  private def recordProblem(problem: RecordProblem): SourceError =
    SourceError.Invalid(NdjsonProblem.InvalidRecord(line, problem))

  private def invalidRecord[T](problem: RecordProblem): Checked[T] = Result.Err(recordProblem(problem))
}
