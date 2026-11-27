package scalean.source.ndjson

import scalean.kernel.environment.{DefinitionSafety, QuotientKind, ReducibilityHints}
import scalean.kernel.term.{BinderInfo, Natural}
import scalean.source.{RecordProblem, SourceError}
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

final private[ndjson] case class ConstantHeader(name: Long, levelParams: Vector[Long], tpe: Long)

final private[ndjson] case class InductiveTypeRecord(
  header: ConstantHeader,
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
  header: ConstantHeader,
  inductive: Long,
  index: Int,
  parameterCount: Int,
  fieldCount: Int,
  isUnsafe: Boolean
)

final private[ndjson] case class RecursorRuleRecord(constructor: Long, fieldCount: Int, rhs: Long)

final private[ndjson] case class RecursorRecord(
  header: ConstantHeader,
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
  case Metadata(formatVersion: String, exporter: Option[String], leanVersion: Option[String])
  case NameEntry(index: Long, spec: NameSpec)
  case LevelEntry(index: Long, spec: LevelSpec)
  case ExprEntry(index: Long, spec: ExprSpec)
  case Axiom(header: ConstantHeader, isUnsafe: Boolean)
  case Definition(
    header: ConstantHeader,
    value: Long,
    hints: ReducibilityHints,
    safety: DefinitionSafety,
    all: Vector[Long]
  )
  case Theorem(header: ConstantHeader, value: Long, all: Vector[Long])
  case Opaque(header: ConstantHeader, value: Long, isUnsafe: Boolean, all: Vector[Long])
  case Quotient(header: ConstantHeader, kind: QuotientKind)
  case Inductive(
    types: Vector[InductiveTypeRecord],
    constructors: Vector[ConstructorRecord],
    recursors: Vector[RecursorRecord]
  )
}

/** Validation of one decoded line: one payload, its index, and fields within their domains. */
final private[ndjson] class RecordValidation(line: Long) {
  private type Checked[T] = Result[T, SourceError]

  def validate(exportLine: ExportLine): Checked[ExportRecord] = exportLine.payloads match {
    case Nil => invalid(RecordProblem.MissingKind)
    case List(payload) => {
      (payload.table, exportLine.indices) match {
        case (None, Nil) => declaration(payload)
        case (None, _) => invalid(RecordProblem.UnexpectedIndex(payload.key))
        case (Some(table), List((indexTable, index))) if indexTable == table => entry(payload, index)
        case (Some(_), Nil) => invalid(RecordProblem.MissingIndex(payload.key))
        case (Some(_), _) => invalid(RecordProblem.UnexpectedIndex(payload.key))
      }
    }
    case several => invalid(RecordProblem.SeveralKinds(several.map(_.key)))
  }

  private def entry(payload: Payload, rawIndex: Long): Checked[ExportRecord] = {
    reference(rawIndex, payload.key).flatMap { index =>
      payload match {
        case Payload.NameString(wire) =>
          reference(wire.pre, "pre").map(prefix => ExportRecord.NameEntry(index, NameSpec.Str(prefix, wire.str)))
        case Payload.NameNumber(wire) => {
          for {
            prefix <- reference(wire.pre, "pre")
            segment <- natural(wire.i, "i")
          } yield ExportRecord.NameEntry(index, NameSpec.Num(prefix, segment))
        }
        case Payload.LevelSucc(predecessor) =>
          reference(predecessor, "succ").map(entry => ExportRecord.LevelEntry(index, LevelSpec.Succ(entry)))
        case Payload.LevelMax(operands) =>
          pair(operands, "max").map((left, right) => ExportRecord.LevelEntry(index, LevelSpec.Max(left, right)))
        case Payload.LevelIMax(operands) =>
          pair(operands, "imax").map((left, right) => ExportRecord.LevelEntry(index, LevelSpec.IMax(left, right)))
        case Payload.LevelParam(name) =>
          reference(name, "param").map(entry => ExportRecord.LevelEntry(index, LevelSpec.Param(entry)))
        case _ => expression(payload).map(ExportRecord.ExprEntry(index, _))
      }
    }
  }

  private def expression(payload: Payload): Checked[ExprSpec] = payload match {
    case Payload.BoundVariable(bvar) => count(bvar, "bvar").map(ExprSpec.BVar(_))
    case Payload.Sort(level) => reference(level, "sort").map(ExprSpec.Sort(_))
    case Payload.Constant(wire) => {
      for {
        name <- reference(wire.name, "name")
        levels <- references(wire.us, "us")
      } yield ExprSpec.Const(name, levels)
    }
    case Payload.Application(wire) => {
      for {
        function <- reference(wire.fn, "fn")
        argument <- reference(wire.arg, "arg")
      } yield ExprSpec.App(function, argument)
    }
    case Payload.Lambda(wire) =>
      binder(wire).map((name, domain, body, info) => ExprSpec.Lambda(name, domain, body, info))
    case Payload.Pi(wire) => binder(wire).map((name, domain, body, info) => ExprSpec.Pi(name, domain, body, info))
    case Payload.Let(wire) => {
      for {
        name <- reference(wire.name, "name")
        tpe <- reference(wire.tpe, "type")
        value <- reference(wire.value, "value")
        body <- reference(wire.body, "body")
      } yield ExprSpec.Let(name, tpe, value, body)
    }
    case Payload.Projection(wire) => {
      for {
        structureName <- reference(wire.typeName, "typeName")
        fieldIndex <- count(wire.idx, "idx")
        struct <- reference(wire.struct, "struct")
      } yield ExprSpec.Projection(structureName, fieldIndex, struct)
    }
    case Payload.NatLiteral(digits) => {
      Result.fromOption(
        Natural.fromDecimal(digits),
        problem(RecordProblem.InvalidNumeral(digits))
      ).map(ExprSpec.NatLiteral(_))
    }
    case Payload.StringLiteral(text) => Result.Ok(ExprSpec.StringLiteral(text))
    case Payload.Annotation(wire) => reference(wire.expr, "expr").map(ExprSpec.Annotated(_))
    case other => throw new IllegalStateException(s"'${other.key}' is not an expression payload")
  }

  private def declaration(payload: Payload): Checked[ExportRecord] = payload match {
    case Payload.Metadata(wire) => {
      Result.Ok(ExportRecord.Metadata(wire.format.version, wire.exporter.flatMap(_.name), wire.lean.flatMap(_.version)))
    }
    case Payload.Axiom(wire) => header(wire.name, wire.levelParams, wire.tpe).map(ExportRecord.Axiom(_, wire.isUnsafe))
    case Payload.Definition(wire) => {
      for {
        constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        hints <- reducibilityHints(wire.hints)
        safety = wire.safety.value
        all <- references(wire.all, "all")
      } yield ExportRecord.Definition(constantHeader, value, hints, safety, all)
    }
    case Payload.Theorem(wire) => {
      for {
        constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        all <- references(wire.all, "all")
      } yield ExportRecord.Theorem(constantHeader, value, all)
    }
    case Payload.Opaque(wire) => {
      for {
        constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
        value <- reference(wire.value, "value")
        all <- references(wire.all, "all")
      } yield ExportRecord.Opaque(constantHeader, value, wire.isUnsafe, all)
    }
    case Payload.Quotient(wire) => {
      for {
        constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
      } yield ExportRecord.Quotient(constantHeader, wire.kind.value)
    }
    case Payload.Inductive(wire) => {
      for {
        types <- Result.traverse(wire.types)(inductiveType)
        constructors <- Result.traverse(wire.ctors)(constructor)
        recursors <- Result.traverse(wire.recs)(recursor)
      } yield ExportRecord.Inductive(types, constructors, recursors)
    }
    case other => throw new IllegalStateException(s"'${other.key}' is not a declaration payload")
  }

  private def inductiveType(wire: InductiveTypeWire): Checked[InductiveTypeRecord] = {
    for {
      constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
      parameterCount <- count(wire.numParams, "numParams")
      indexCount <- count(wire.numIndices, "numIndices")
      all <- references(wire.all, "all")
      constructors <- references(wire.ctors, "ctors")
      nestedCount <- count(wire.numNested, "numNested")
    } yield InductiveTypeRecord(
      constantHeader,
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
      constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
      inductive <- reference(wire.induct, "induct")
      index <- count(wire.cidx, "cidx")
      parameterCount <- count(wire.numParams, "numParams")
      fieldCount <- count(wire.numFields, "numFields")
    } yield ConstructorRecord(constantHeader, inductive, index, parameterCount, fieldCount, wire.isUnsafe)
  }

  private def recursor(wire: RecursorWire): Checked[RecursorRecord] = {
    for {
      constantHeader <- header(wire.name, wire.levelParams, wire.tpe)
      all <- references(wire.all, "all")
      parameterCount <- count(wire.numParams, "numParams")
      indexCount <- count(wire.numIndices, "numIndices")
      motiveCount <- count(wire.numMotives, "numMotives")
      minorCount <- count(wire.numMinors, "numMinors")
      rules <- Result.traverse(wire.rules)(recursorRule)
    } yield RecursorRecord(
      constantHeader,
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

  private def header(name: Long, levelParams: Vector[Long], tpe: Long): Checked[ConstantHeader] = {
    for {
      nameIndex <- reference(name, "name")
      parameters <- references(levelParams, "levelParams")
      typeIndex <- reference(tpe, "type")
    } yield ConstantHeader(nameIndex, parameters, typeIndex)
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
    if value >= 0 then Result.Ok(value) else invalid(RecordProblem.OutOfRange(field, BigInt(value)))
  }

  /** Counts, positions and heights are natural numbers that the kernel represents as `Int`. */
  private def count(value: Long, field: String): Checked[Int] = {
    if value >= 0 && value.isValidInt then Result.Ok(value.toInt)
    else invalid(RecordProblem.OutOfRange(field, BigInt(value)))
  }

  private def natural(value: BigInt, field: String): Checked[Natural] = {
    Result.fromOption(Natural.from(value), problem(RecordProblem.OutOfRange(field, value)))
  }

  private def problem(recordProblem: RecordProblem): SourceError = SourceError.InvalidRecord(line, recordProblem)

  private def invalid[T](recordProblem: RecordProblem): Checked[T] = Result.Err(problem(recordProblem))
}
