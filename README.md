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

## Usage

```sh
sbt "run [--nat-literal-limit BYTES] [--stack-size BYTES] [--verbose] FILE|-"
```

The checker reads an NDJSON export from `FILE` (or standard input for `-`), prints its verdict
(`accepted`, `rejected`, `declined` or `error`) and exits with 0, 1, 2 or 3 respectively, or 64
for an invalid command line; diagnostics go to standard error. sbt forwards standard input to the
checker when it runs in the foreground:

```sh
sbt --server "run -" < export.ndjson
```
