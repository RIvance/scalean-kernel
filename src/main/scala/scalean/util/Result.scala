package scalean.util

/** The outcome of an operation that can fail with a structured, recoverable error. */
enum Result[+T, +E] {
  case Ok(value: T)
  case Err(error: E)

  def isOk: Boolean = this match {
    case Result.Ok(_) => true
    case Result.Err(_) => false
  }

  def map[U](transform: T => U): Result[U, E] = this match {
    case Result.Ok(value) => Result.Ok(transform(value))
    case Result.Err(error) => Result.Err(error)
  }

  /** Keeps the error alternatives of both steps instead of widening them to a common supertype. */
  def flatMap[U, F](transform: T => Result[U, F]): Result[U, E | F] = this match {
    case Result.Ok(value) => transform(value)
    case Result.Err(error) => Result.Err(error)
  }
}

object Result {
  def fromOption[T, E](value: Option[T], ifEmpty: => E): Result[T, E] = value match {
    case Some(present) => Result.Ok(present)
    case None => Result.Err(ifEmpty)
  }

  /** Transforms the elements in order, stopping at the first failure. */
  def traverse[T, U, E](values: IterableOnce[T])(transform: T => Result[U, E]): Result[Vector[U], E] = {
    foldLeft(values, Vector.empty[U]) { (accumulated, value) =>
      transform(value).map(accumulated :+ _)
    }
  }

  /** Threads an accumulator through the elements in order, stopping at the first failure. */
  def foldLeft[T, U, E](values: IterableOnce[T], initial: U)(step: (U, T) => Result[U, E]): Result[U, E] = {
    val iterator = values.iterator

    @annotation.tailrec
    def loop(accumulated: U): Result[U, E] = {
      if !iterator.hasNext then {
        Result.Ok(accumulated)
      } else {
        step(accumulated, iterator.next()) match {
          case Result.Ok(next) => loop(next)
          case Result.Err(error) => Result.Err(error)
        }
      }
    }

    loop(initial)
  }

}
