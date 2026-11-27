package scalean.source.ndjson

import scala.collection.immutable.LongMap

import scalean.kernel.environment.{ConstantInfo, ConstantVal, RecursorRule}
import scalean.kernel.term.{Expr, Level, Literal, Name}
import scalean.source.{SourceDeclaration, SourceError, TableKind}
import scalean.util.Result

/**
 * The name, level and expression tables of an export after some prefix of its lines. Each index
 * is defined once, before it is used, in any order; name 0 is the anonymous name and level 0 is
 * `zero`. Expressions refer to the table's values, so the resolved terms share exactly as the
 * export does.
 */
final private[ndjson] case class ExportTables(
  names: LongMap[Name],
  levels: LongMap[Level],
  expressions: LongMap[Expr]
) {
  private type Checked[T] = Result[T, SourceError]

  /** The tables extended by an entry record, or a declaration record resolved against them. */
  def absorb(record: ExportRecord, line: Long): Checked[(ExportTables, Option[SourceDeclaration])] = {
    val resolution = Resolution(line)
    record match {
      case ExportRecord.NameEntry(index, spec) => {
        for {
          name <- resolution.name(spec)
          names <- define(this.names, TableKind.Name, index, name, line)
        } yield (copy(names = names), None)
      }
      case ExportRecord.LevelEntry(index, spec) => {
        for {
          level <- resolution.level(spec)
          levels <- define(this.levels, TableKind.Level, index, level, line)
        } yield (copy(levels = levels), None)
      }
      case ExportRecord.ExprEntry(index, spec) => {
        for {
          expression <- resolution.expression(spec)
          expressions <- define(this.expressions, TableKind.Expression, index, expression, line)
        } yield (copy(expressions = expressions), None)
      }
      case declaration => resolution.declaration(declaration).map(resolved => (this, Some(resolved)))
    }
  }

  private def define[T](table: LongMap[T], kind: TableKind, index: Long, value: T, line: Long): Checked[LongMap[T]] = {
    if table.contains(index) then Result.Err(SourceError.DuplicateDefinition(line, kind, index))
    else Result.Ok(table.updated(index, value))
  }

  /** Resolution of the references of the record on one line. */
  final private case class Resolution(line: Long) {
    private def lookup[T](table: LongMap[T], kind: TableKind, index: Long): Checked[T] = {
      Result.fromOption(table.get(index), SourceError.UndefinedReference(line, kind, index))
    }

    def nameAt(index: Long): Checked[Name] = lookup(names, TableKind.Name, index)
    def levelAt(index: Long): Checked[Level] = lookup(levels, TableKind.Level, index)
    def expressionAt(index: Long): Checked[Expr] = lookup(expressions, TableKind.Expression, index)

    private def namesAt(indices: Vector[Long]): Checked[List[Name]] = Result.traverse(indices)(nameAt).map(_.toList)

    def name(spec: NameSpec): Checked[Name] = spec match {
      case NameSpec.Str(prefix, segment) => nameAt(prefix).map(_.str(segment))
      case NameSpec.Num(prefix, segment) => nameAt(prefix).map(_.num(segment))
    }

    def level(spec: LevelSpec): Checked[Level] = spec match {
      case LevelSpec.Succ(predecessor) => levelAt(predecessor).map(Level.Succ(_))
      case LevelSpec.Max(left, right) => levelAt(left).flatMap(first => levelAt(right).map(Level.Max(first, _)))
      case LevelSpec.IMax(left, right) => levelAt(left).flatMap(first => levelAt(right).map(Level.IMax(first, _)))
      case LevelSpec.Param(parameter) => nameAt(parameter).map(Level.Param(_))
    }

    def expression(spec: ExprSpec): Checked[Expr] = spec match {
      case ExprSpec.BVar(index) => Result.Ok(Expr.BVar(index))
      case ExprSpec.Sort(level) => levelAt(level).map(Expr.Sort(_))
      case ExprSpec.Const(name, levels) => {
        for {
          constantName <- nameAt(name)
          constantLevels <- Result.traverse(levels)(levelAt)
        } yield Expr.Const(constantName, constantLevels.toList)
      }
      case ExprSpec.App(function, argument) => {
        for {
          resolvedFunction <- expressionAt(function)
          resolvedArgument <- expressionAt(argument)
        } yield Expr.App(resolvedFunction, resolvedArgument)
      }
      case ExprSpec.Lambda(name, domain, body, info) => {
        for {
          binderName <- nameAt(name)
          binderDomain <- expressionAt(domain)
          binderBody <- expressionAt(body)
        } yield Expr.Lambda(binderName, binderDomain, binderBody, info)
      }
      case ExprSpec.Pi(name, domain, body, info) => {
        for {
          binderName <- nameAt(name)
          binderDomain <- expressionAt(domain)
          binderBody <- expressionAt(body)
        } yield Expr.Pi(binderName, binderDomain, binderBody, info)
      }
      case ExprSpec.Let(name, tpe, value, body) => {
        for {
          binderName <- nameAt(name)
          binderType <- expressionAt(tpe)
          boundValue <- expressionAt(value)
          binderBody <- expressionAt(body)
        } yield Expr.Let(binderName, binderType, boundValue, binderBody)
      }
      case ExprSpec.Projection(structureName, fieldIndex, struct) => {
        for {
          resolvedName <- nameAt(structureName)
          resolvedStruct <- expressionAt(struct)
        } yield Expr.Projection(resolvedName, fieldIndex, resolvedStruct)
      }
      case ExprSpec.NatLiteral(value) => Result.Ok(Expr.Lit(Literal.NatValue(value)))
      case ExprSpec.StringLiteral(value) => Result.Ok(Expr.Lit(Literal.StringValue(value)))
      case ExprSpec.Annotated(expression) => expressionAt(expression)
    }

    private def constantVal(header: ConstantHeader): Checked[ConstantVal] = {
      for {
        name <- nameAt(header.name)
        levelParams <- namesAt(header.levelParams)
        tpe <- expressionAt(header.tpe)
      } yield ConstantVal(name, levelParams, tpe)
    }

    def declaration(record: ExportRecord): Checked[SourceDeclaration] = record match {
      case ExportRecord.Metadata(version, exporter, leanVersion) => {
        if version == NdjsonSource.formatVersion then
          Result.Ok(SourceDeclaration.Header(version, exporter, leanVersion))
        else Result.Err(SourceError.UnsupportedFormat(version))
      }
      case ExportRecord.Axiom(header, isUnsafe) => {
        constantVal(header).map(value => SourceDeclaration.Constant(ConstantInfo.Axiom(value, isUnsafe)))
      }
      case ExportRecord.Definition(header, body, hints, safety, all) => {
        for {
          value <- constantVal(header)
          resolvedBody <- expressionAt(body)
          allNames <- namesAt(all)
        } yield SourceDeclaration.Constant(ConstantInfo.Definition(value, resolvedBody, hints, safety, allNames))
      }
      case ExportRecord.Theorem(header, body, all) => {
        for {
          value <- constantVal(header)
          resolvedBody <- expressionAt(body)
          allNames <- namesAt(all)
        } yield SourceDeclaration.Constant(ConstantInfo.Theorem(value, resolvedBody, allNames))
      }
      case ExportRecord.Opaque(header, body, isUnsafe, all) => {
        for {
          value <- constantVal(header)
          resolvedBody <- expressionAt(body)
          allNames <- namesAt(all)
        } yield SourceDeclaration.Constant(ConstantInfo.Opaque(value, resolvedBody, isUnsafe, allNames))
      }
      case ExportRecord.Quotient(header, kind) => {
        constantVal(header).map(value => SourceDeclaration.Constant(ConstantInfo.Quotient(value, kind)))
      }
      case ExportRecord.Inductive(types, constructors, recursors) => {
        for {
          resolvedTypes <- Result.traverse(types)(inductiveType)
          resolvedConstructors <- Result.traverse(constructors)(constructor)
          resolvedRecursors <- Result.traverse(recursors)(recursor)
        } yield SourceDeclaration.InductiveBlock(resolvedTypes, resolvedConstructors, resolvedRecursors)
      }
      case ExportRecord.NameEntry(_, _) | ExportRecord.LevelEntry(_, _) | ExportRecord.ExprEntry(_, _) => {
        throw new IllegalStateException("table entries are not declarations")
      }
    }

    private def inductiveType(record: InductiveTypeRecord): Checked[ConstantInfo.Inductive] = {
      for {
        value <- constantVal(record.header)
        all <- namesAt(record.all)
        constructors <- namesAt(record.constructors)
      } yield ConstantInfo.Inductive(
        value,
        record.parameterCount,
        record.indexCount,
        all,
        constructors,
        record.nestedCount,
        record.isRecursive,
        record.isUnsafe,
        record.isReflexive
      )
    }

    private def constructor(record: ConstructorRecord): Checked[ConstantInfo.Constructor] = {
      for {
        value <- constantVal(record.header)
        inductive <- nameAt(record.inductive)
      } yield ConstantInfo.Constructor(
        value,
        inductive,
        record.index,
        record.parameterCount,
        record.fieldCount,
        record.isUnsafe
      )
    }

    private def recursor(record: RecursorRecord): Checked[ConstantInfo.Recursor] = {
      for {
        value <- constantVal(record.header)
        all <- namesAt(record.all)
        rules <- Result.traverse(record.rules) { rule =>
          for {
            constructor <- nameAt(rule.constructor)
            rhs <- expressionAt(rule.rhs)
          } yield RecursorRule(constructor, rule.fieldCount, rhs)
        }
      } yield ConstantInfo.Recursor(
        value,
        all,
        record.parameterCount,
        record.indexCount,
        record.motiveCount,
        record.minorCount,
        rules.toList,
        record.isK,
        record.isUnsafe
      )
    }
  }
}

private[ndjson] object ExportTables {
  val initial: ExportTables = ExportTables(LongMap(0L -> Name.Anonymous), LongMap(0L -> Level.Zero), LongMap.empty)
}
