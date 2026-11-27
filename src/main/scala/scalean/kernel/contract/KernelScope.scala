package scalean.kernel.contract

import scala.util.boundary

import scalean.util.Result

/**
 * The capability to abort the current kernel operation with a structured error. Inference,
 * reduction and conversion recurse into each other; a failure anywhere leaves the whole operation
 * through this scope and reaches the caller of `KernelScope.run` as `Result.Err`.
 */
final class KernelScope private (label: boundary.Label[Result[Nothing, KernelError]]) {
  def fail(error: KernelError): Nothing = boundary.break(Result.Err(error))(using label)
}

object KernelScope {
  def run[T](body: KernelScope ?=> T): Result[T, KernelError] = {
    boundary[Result[T, KernelError]] { label ?=>
      Result.Ok(body(using new KernelScope(label)))
    }
  }
}
