# scalean-kernel

An independent implementation of the Lean 4 kernel in Scala 3. It checks Lean environments
exported in the [lean4export](https://github.com/leanprover/lean4export) NDJSON format: it
re-checks every declaration against Lean's type theory and regenerates everything the kernel
derives (inductive types' constructors and recursors, the quotient package) instead of trusting
the export.

## Documentation

- [docs/design.md](docs/design.md): architecture, representations, algorithms and rules, and the
  deviations from Lean's reference kernel.
- [STYLE.md](STYLE.md): Scala style.

## Building

Requires JDK 21 and sbt (the build pins sbt 2.0.9 and Scala 3.8.4).

```sh
sbt compile
sbt test
sbt scalafmtCheckAll
```
