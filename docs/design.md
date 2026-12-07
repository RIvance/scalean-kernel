# scalean-kernel design

scalean-kernel is an independent implementation of the Lean 4 kernel in Scala 3: the type checker
that decides whether declarations are well typed in Lean's type theory. It checks environments
exported in lean4export's NDJSON format, re-checking every declaration and regenerating
everything the kernel derives instead of trusting the export.

**Reference.** The kernel of Lean v4.35/v4.36 (C++, `src/kernel`). Rules are cited by the
reference's function names (`is_def_eq_core`, `inductive_reduce_rec`, …); §18 lists every
deliberate deviation.

**Priorities.** Soundness first: no ill-typed declaration is accepted. Then completeness with
respect to the reference: what it accepts is accepted. Then clarity: the code reads like the rules
it implements. Algorithms stay polynomial wherever the reference's are; beyond that, no design
choice is made for speed.

## 1. Scope

- Universe levels; sorts, constants, Π, λ, `let`, applications, projections and literals.
- Definitional equality with β, δ, ζ, η, ι (recursors, K-like reduction, structure η on major
  premises), proof irrelevance, structure and unit η, quotient reduction.
- Mutual and nested inductive types with generated recursors; the quotient package; the `Nat`
  and `String` literal extensions.
- Axioms, definitions, theorems, opaque constants, mutual unsafe and partial definitions, and
  the safety rules relating them.
- Verification that every derived constant of an export (inductive types, constructors,
  recursors, quotient constants) equals the one the kernel derives.

Out of scope: elaboration, tactics, and native evaluation (`Lean.reduceBool`, `Lean.reduceNat`).
The reference kernel has no native evaluation either; proofs that need it fail to type check in
both.

## 2. Principles

**Values and owners.** Names, levels, terms, constants and environments are immutable values.
Behaviour intrinsic to a value is a method of its type (`term.instantiate(…)`,
`level.isNeverZero`); relations between peers are neutral functions (`LevelOrder.isGeq(l₁, l₂)`).
State exists only in services with a stated lifetime: a checking session (one declaration), a
source fold (one input), a replay (one run). It is private and never escapes.

**Sharing.** Lean terms share subterms: an export, and every environment, describes a DAG whose
unfolding as a tree can be exponentially large. A computation that recurses into subterms
without regard to sharing is therefore exponential in the depth of a term. This is the only
reason the kernel memoizes (§17): derived properties are fields of each node; a traversal
remembers its result per node and binder depth, and a comparison per pair of nodes; a program
binds a shared subterm once, so that it is evaluated once; a value remembers its normal form and
type, a thunk its value, and a checking session the constants it has instantiated and the
equalities it has proven.

**Fidelity where observable.** Where the reference's choices can be observed, the kernel makes
the same ones: generated constants are compared with exported ones structurally, so universe
simplification and generated names follow the reference exactly; the order of conversion steps
determines which equalities are found and whether checking terminates, so it follows the
reference exactly.

**Failures.** Recoverable failures are structured values (`Result[T, E]` with error enums).
Inside one kernel operation they propagate through a typed capability (§6); exceptions signal
violated internal invariants only. The kernel performs no I/O and reads no process
configuration.

## 3. Architecture

### 3.1 Packages

| Package | Responsibility | Depends on |
|---|---|---|
| `scalean.util` | `Result`, `Memo`, `MemoSet`, `IdentityKey`, `Duplicates`, `IndexTable` | — |
| `scalean.kernel.term` | Names, natural numbers, levels, literals, terms and their operations; programs, terms compiled for evaluation | `util` |
| `scalean.kernel.environment` | Constants, declarations, the environment | `kernel.term` |
| `scalean.kernel.contract` | What every kernel operation shares: `Admission`, `Admissibility`, `KernelError`, `KernelConfig`, `KernelScope` | `kernel.environment`, `kernel.term`, `util` |
| `scalean.kernel.quotient` | The quotient package | `kernel.contract`, `kernel.environment` |
| `scalean.kernel.semantic` | Values: evaluation of programs, reduction, and the identity of the terms thunks and values stand for; the `Nat` operations | `kernel.quotient`, `kernel.contract`, `kernel.environment` |
| `scalean.kernel.typing` | Checking sessions on values: inference, the types of values, conversion, and the syntactic view | `kernel.semantic`, `kernel.quotient`, `kernel.contract`, `kernel.environment` |
| `scalean.kernel.inductive` | Inductive declarations and their recursors | `kernel.typing` |
| `scalean.kernel` | `Kernel`: admission of declarations | `kernel.inductive`, `kernel.typing`, `kernel.quotient` |
| `scalean.source` | The input contract: `DeclarationSource`, `SourceDeclaration`, `Provenance`, `SourceError`, `InputProblem` | `kernel.environment` |
| `scalean.source.ndjson` | lean4export NDJSON exports as a declaration source | `source`, uPickle |
| `scalean.replay` | Admits a source's declarations, several at once, and verifies the derived ones | `kernel`, `source` |
| `scalean.cli` | Command line, verdicts, exit codes, diagnostics | `replay`, `source.ndjson`, picocli |

### 3.2 Data flow

```text
NDJSON line ─uPickle────────▶ ExportLine ─validate─▶ ExportRecord ─resolve─▶ SourceDeclaration
                                                                                     │
          ReplayNode (position, task, dependencies) ◀─read─ ReplayReader ◀───────────┘
                │
     Schedule ──┴─▶ workers: Kernel.add(environment before the node, declaration)
                                          └─▶ outcomes ─▶ conclusion ─▶ verdict ─▶ exit code
```

### 3.3 Trusted base

Soundness depends on `scalean.kernel`, on the replay's comparison of derived constants, and on
the resolution of export indices into terms (a mistake there changes what is checked). JSON
decoding below resolution and the rendering of diagnostics are not trusted.

## 4. Terms (`scalean.kernel.term`)

### 4.1 Names

```scala
enum Name {
  case Anonymous
  case Str(prefix: Name, segment: String)
  case Num(prefix: Name, segment: Natural)
}
```

Structural equality. A name computes its hash once, when it is made, from its prefix's and its
last segment's, as the reference's names do: names key the environment and every table by
constant. Operations: `str`, `num`, `isPrefixOf`, `replacePrefix`, `append`, and
`withIndexSuffix(i)`, the reference's `append_after(i)` (`u` becomes `u_1`).

### 4.2 Natural numbers

`Natural` is an opaque type over `BigInt`, constructed only from non-negative values. It owns
Lean's `Nat` semantics: truncated subtraction, `x / 0 = 0`, `x % 0 = x`, `gcd`, bitwise
operations, shifts, powers, and its size in bits and bytes.

### 4.3 Universe levels

```scala
enum Level {
  case Zero
  case Succ(predecessor: Level)
  case Max(left: Level, right: Level)
  case IMax(left: Level, right: Level)
  case Param(name: Name)
}
```

For a valuation σ of the parameters:

```text
⟦zero⟧σ = 0      ⟦succ ℓ⟧σ = ⟦ℓ⟧σ + 1      ⟦max a b⟧σ = max(⟦a⟧σ, ⟦b⟧σ)      ⟦param p⟧σ = σ(p)
⟦imax a b⟧σ = 0 if ⟦b⟧σ = 0, otherwise max(⟦a⟧σ, ⟦b⟧σ)
```

- `Level.max` and `Level.imax` are the reference's simplifying constructors (`mk_max`,
  `mk_imax`). `instantiate` substitutes parameters, keeps unchanged nodes and rebuilds changed
  ones through these constructors, exactly as the reference does: generated recursor types expose
  the result.
- `isNeverZero` and `isAlwaysZero` are the reference's syntactic tests (`is_not_zero`,
  `normalizes_to_zero`). Both are complete: level operations are monotone in σ, so a level is
  never zero iff it is non-zero at the zero valuation, which the rules compute.

### 4.4 Level order

`LevelOrder.isGeq(l₁, l₂)` decides ∀σ. ⟦l₁⟧σ ≥ ⟦l₂⟧σ; `isEquivalent` decides both directions.

1. `imax a b` becomes `max a b` when `b` is never zero, and `zero` when `b` is always zero.
2. If an `imax a b` remains, a parameter `p` occurs in `b` outside every `succ`. Both cases are
   decided: `p := zero`, and `p := succ p`, where the new `p` stands for σ(p) − 1. Since
   ∀σ.φ ⇔ ∀σ.φ[p := 0] ∧ ∀σ.φ[p := p + 1], each split preserves the answer. Once no parameter of
   `b` occurs outside a `succ`, `b` is zero at the zero valuation only if it is always zero, so
   step 1 resolves the `imax`.
3. Without `imax`, a level is the maximum of terms `p + k` and constants `k`. `l₁ ≥ l₂` iff every
   term of `l₂` is dominated by one term of `l₁`: `p + k` by some `p + k′` with `k′ ≥ k` (take σ(p)
   large and every other parameter zero), a constant `k` by any term of offset at least `k`.

The procedure is complete, and exponential only in the number of distinct parameters it splits,
which the declaration's universe parameters bound. The reference compares normal forms
syntactically, which is sound but incomplete; completeness only accepts more valid declarations.

### 4.5 Literals

```scala
enum Literal {
  case NatValue(value: Natural)
  case StringValue(value: String)
}
```

A literal knows its type (`Nat` or `String`) and its constructor form: `0` is `Nat.zero`,
`n + 1` is `Nat.succ n`, and a string is `String.ofList [Char.ofNat c₁, …, Char.ofNat cₙ]` over
its Unicode code points. The constants it stands for are its type and those of its constructor
forms. A number hashes by its length in bits and its lowest 64 bits, as the reference's numbers
hash by their lowest word: hashing a literal, and so any term or value, costs the same whatever
the size of its numbers; numbers that agree on that part are told apart by equality.

### 4.6 Expressions

```scala
enum Expr {
  case BVar(index: Int)
  case FVar(local: Local)
  case Sort(level: Level)
  case Const(name: Name, levels: List[Level])
  case App(function: Expr, argument: Expr)
  case Lambda(name: Name, domain: Expr, body: Expr, info: BinderInfo)
  case Pi(name: Name, domain: Expr, body: Expr, info: BinderInfo)
  case Let(name: Name, tpe: Expr, value: Expr, body: Expr)
  case Lit(literal: Literal)
  case Projection(structureName: Name, fieldIndex: Int, struct: Expr)
}
```

**Locally nameless.** Bound variables are de Bruijn indices. Checking goes under a binder by
instantiating it with a fresh `Local`: a free variable that carries its name, its type and, for a
`let`, its value. No separate local context exists, and every open term mentions only locals that
are unique within the declaration being checked. Locals are equal iff their ids are; ids come from
a `LocalSupply` that belongs to the admission of one declaration. Every admitted constant is
closed, so locals never outlive their declaration. A local holds its type and value as terms, given
when it is made: a local opened on values (§10.1) is given their terms, and holds nothing of the
values.

**Derived properties.** Each node holds as data, computed when it is made from its own fields and
the properties of its children, in constant time and without recursion:

- `looseBVarRange`: one more than the largest loose bound-variable index, zero for a closed term;
- `hasFreeVariables`, `hasLevelParams`;
- `structuralHash`, a 64-bit hash consistent with equality. Along a chain of applications each
  node's hash is one fixed function of the hash below it, and an iterated b-bit function repeats
  after about 2^(b/2) steps; past that point every node collides with an earlier one and equality
  checks walk the chain. 64 bits put that point beyond any term that fits in memory. The hash is
  built node by node by `StructuralHash`, so that whatever stands for a term in another
  representation (a program, a thunk, a value) can hash as that term.

**Equality is alpha-equivalence**: structure with binder names and binder information ignored, as
in Lean's `Expr.eqv`. One comparison decides each pair of nodes once.

**Binding.** `instantiate`, `instantiateReversed`, `abstractOver`, `liftLooseBVars`,
`instantiateLevelParams` and `rewrite` are one traversal: a rule decides a subterm outright or lets
the traversal descend into it. A subterm without the variables the operation touches (by the
derived properties) is its own result; a node reached again at the same binder depth reuses its
result; a node whose children are unchanged is kept. `Expr.pis` and `Expr.lambdas` close a
telescope of locals with binders; a `let`-bound local becomes a `let`.
Queries are traversals of the same kind: `existsSubterm`, and `collect`, a top-down search whose
selector finds a value at a subterm, skips it, or descends. A search visits each node once per
binder depth and yields the findings in the order of their first occurrence (function before
argument, domain before body), so their number is bounded by the nodes of the DAG, not its paths.

**Type annotations.** `consumeTypeAnnotations` removes `optParam α d`, `autoParam α t`,
`outParam α` and `semiOutParam α` at the head, repeatedly, as Lean's `Expr.consumeTypeAnnotations`
does. Recursor generation applies it to binder domains, so the exact set is observable.

### 4.7 Known names

`KnownNames` is the single table of names with fixed meaning: the prelude constants the kernel
interprets (literal types and operations, `Eq`, the quotient constants, the type annotations,
`eagerReduce`) and the reference's naming conventions for what it generates (recursors `T.rec`,
auxiliary types `_nested.I_k`, the elimination universe `u`, the quotient universes `u` and `v`,
binder names of generated recursors).

### 4.8 Programs

```scala
final class Program(val leaves: Vector[Leaf], val body: Code)

enum Leaf {
  case Sort(level: Level)
  case Constant(name: Name, levels: List[Level])
  case Lit(literal: Literal)
  case Free(local: Local)
}

enum Code {
  case Slot(index: Int)
  case Application(function: Code, argument: Code)
  case Lambda(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Pi(name: Name, domain: Code, body: Abstraction, info: BinderInfo)
  case Let(name: Name, tpe: Code, value: Code, body: Abstraction)
  case Projection(structure: Name, field: Int, struct: Code)
  case Share(value: Code, body: Code)
}

final class Abstraction(val captures: Vector[Code], val body: Code)
```

A program is a closed term compiled for evaluation (`Program.of`): code over the *slots* of a
*frame*, in which sharing is explicit. A frame is one activation of a piece of code. The root frame
holds the program's leaves; the frame of an abstraction holds its captures, then its argument;
each `Share` met on the way binds the next slot. Leaves are the only place a universe level occurs,
so a program is activated at other levels by instantiating its leaves alone.

- **Full laziness.** A subterm that does not mention a binder is bound outside it, in the frame of
  the innermost binder it mentions, and captured by the abstractions in between: each abstraction
  captures exactly what its body reads, and its captures are code in the frame where it is closed.
- **Sharing.** A subterm read more than once in a frame is bound once, by a `Share` at its
  immediate dominator among the subterms of that frame, so that its value is made only on a path
  that reads it; a subterm read once is written where it is read.
- **Meanings.** Subterms are grouped by what they mean, not by the objects that hold them: a
  subterm's meaning is its constructor over the meanings of its children, a bound variable meaning
  the binder it refers to. Binders are equivalent up to an order-preserving renumbering of their
  loose bound variables, together with the binders those variables refer to, so the same binder
  under more binders, at other indices, is compiled once. A hash of each binder's shape, in which
  every bound variable counts alike, and a comparison of the two bodies decide it.

Slots are counted within one frame, so code means the same wherever it occurs. A compilation's
tables (the outlines of its open nodes, meanings by node and scope, binders by key, the
comparisons of binder bodies) belong to it and keep it polynomial on a DAG. An open node's outline
is what the compiler alone reads of it: which loose bound variables occur, and a hash of its shape
in which every bound variable counts alike. It is found once per node the compiler visits; terms
keep only the range of their loose bound variables. A closed node's shape is its structural hash,
so it needs no outline. Binders the comparison finds equivalent have equal shapes: it compares
subterms that mention no variable bound outside the two binders by alpha-equivalence, which
preserves both hashes, and any other pair it finds equivalent mentions such a variable on both
sides, so both are open and their shapes combine alike.

A program holds nothing of a checking session: it is a function of its term, and reading it back
(`Program.term`) gives that term again, up to alpha-equivalence. Reading is one fold over the code,
`Program.Reading` over a `TermAlgebra`, which builds the term or only its structural hash. A
frame's entries are relative to the start of its code: a variable is its de Bruijn index there,
and code in another frame carries the binders between the two starts. A slot is read where it is
used, at its depth from the start of its frame's code, once per depth. A reading makes one frame
for each abstraction and its captures as its body sees them, and one for each frame and a share
bound in it, so code read again binds the same slots, and a binder entered at depths that shift its
captures alike is read once. The programs of constants and locals are lazy fields of them: the
type of every constant (`ConstantVal.typeProgram`), the value δ-reduction unfolds a definition or
theorem to (`Unfolding.program`), the right-hand side of each recursor rule
(`RecursorRule.program`), and the type and value of a local. The constructor form of a literal is
compiled where it is needed and not kept: the form of `n + 1` holds the literal `n`, so a literal
that kept its form would keep every literal below it once counted down.

## 5. Constants and environments (`scalean.kernel.environment`)

```scala
final case class ConstantVal(name: Name, levelParams: List[Name], tpe: Expr)

enum ConstantInfo {
  case Axiom(value: ConstantVal, isUnsafe: Boolean)
  case Definition(value: ConstantVal, body: Expr, hints: ReducibilityHints, safety: DefinitionSafety, all: List[Name])
  case Theorem(value: ConstantVal, body: Expr, all: List[Name])
  case Opaque(value: ConstantVal, body: Expr, isUnsafe: Boolean, all: List[Name])
  case Quotient(value: ConstantVal, kind: QuotientKind)
  case Inductive(value: ConstantVal, parameterCount: Int, indexCount: Int, all: List[Name],
    constructors: List[Name], nestedCount: Int, isRecursive: Boolean, isUnsafe: Boolean, isReflexive: Boolean)
  case Constructor(value: ConstantVal, inductive: Name, index: Int, parameterCount: Int, fieldCount: Int,
    isUnsafe: Boolean)
  case Recursor(value: ConstantVal, all: List[Name], parameterCount: Int, indexCount: Int, motiveCount: Int,
    minorCount: Int, rules: List[RecursorRule], isK: Boolean, isUnsafe: Boolean)
}

enum Declaration {
  case AxiomDeclaration(constant: ConstantInfo.Axiom)
  case DefinitionDeclaration(constant: ConstantInfo.Definition)
  case TheoremDeclaration(constant: ConstantInfo.Theorem)
  case OpaqueDeclaration(constant: ConstantInfo.Opaque)
  case MutualDefinitionDeclaration(constants: List[ConstantInfo.Definition])
  case QuotientDeclaration
  case InductiveDeclaration(levelParams: List[Name], parameterCount: Int, types: List[InductiveType], isUnsafe: Boolean)
}
```

These mirror Lean's `ConstantInfo` and `Declaration`. Constants are equal when all their fields
are, terms compared by alpha-equivalence and level parameters by name: the equality Lean's own
replay of an environment uses. δ-reduction unfolds definitions and theorems
(`ConstantInfo.unfolding`): a definition at its own hints, a theorem at the opaque hint; opaque
constants and axioms never unfold. Reducibility hints order unfolding
(`ReducibilityHints.unfoldingOrder`): abbreviations first, opaque hints (theorems among them)
last, the greater height first among regular definitions, both sides for equal hints.

The arguments of an application of a recursor, a constructor or an inductive type are read by
the parts of the constant's telescope: `RecursorArguments` gives the parameters, motives and minor
premises, the major premise, and whether the application ends with it; `ConstructorArguments` the
parameters and fields; `InductiveArguments` the parameters and whether the indices follow. A
recursor rule gives the fields of an application of its constructor (`RecursorRule.fieldsOf`).

An `EnvironmentHistory` holds the constants of a sequence of declarations in one persistent map,
each with the position of the declaration that introduced it. `before(position)` is an
`Environment`: the constants of the declarations before `position`, without a copy. A constant
whose name the history already holds does not replace the earlier one: declaring a name again is
the later declaration's error, and the declarations in between still see the first constant.

An `Environment` is such a prefix of a history plus the constants added to it since. Adding
returns a successor; temporary environments (block types declared as axioms while constructors
are checked, auxiliary types of nested inductives) are successors that are simply dropped. The
quotient package is declared when `Quot` is the quotient constant.

## 6. Kernel operations (`scalean.kernel`, `scalean.kernel.contract`)

```scala
object Kernel {
  def add(environment: Environment, declaration: Declaration, config: KernelConfig): Result[Admission, KernelError]
}

final case class Admission(environment: Environment, constants: Vector[ConstantInfo])
```

`Admission` belongs to `scalean.kernel.contract`, with `Admissibility`, the checks every admission
shares: fresh names, distinct universe parameters, closed terms. `Admission.constants` lists what
the declaration added: for an inductive declaration its types,
then their constructors, then the recursors (those of auxiliary types last).

`KernelConfig` holds the options of the kernel, each documented with its default: the bound on the
size of `Nat` literals (§13).

`KernelError` is an enum of structured failures, refined by nested enums: references (unknown or
redeclared constants, level parameter misuse, unsafe or partial references, free variables in a
declaration), typing (loose bound variables, sorts or functions expected, type mismatches, invalid projections, theorems that are
not propositions), declaration groups (mutual definitions, inductive declarations, the quotient
prerequisite), and resources (`ResourceLimitExceeded`: a configured bound was reached, which says
nothing about the declaration's validity).

**Propagation.** Inference, reduction and conversion call each other recursively. A failure
aborts the whole operation through `KernelScope`, a typed capability wrapping a
`scala.util.boundary` label for `Result.Err[KernelError]`; the boundary is opened by `Kernel.add`,
so callers only see `Result`.

## 7. Checking sessions (`scalean.kernel.typing`)

A `Session` is one checking session: an environment snapshot, the universe parameters checked
terms may mention, a safety mode, the configuration, the local supply of the declaration, and the
failure scope. A session serves one check of a declaration, or one phase of an inductive
declaration, since each phase sees a different environment. It evaluates terms into values (§10),
reduces them (§8), infers their types (this section) and decides their definitional equality (§9);
these parts call each other. Every value and thunk a session makes belongs to it.

The kernel checks the headers and values of definitions, theorems, opaque constants and axioms
with sessions on values. The inductive module, whose outputs are syntax that is compared with the
export, uses a session through `SyntacticView`: its judgements on closed terms, with types and weak
head normal forms as terms (§10.1), so that it walks telescopes and checks positivity on the
shapes the reference's terms have.

Inference (`infer_type_core`) runs in a checking mode, which verifies every premise, or an
inferring mode, which trusts that the term is well typed and only computes its type. Writing `Γ`
for the variables in scope:

```text
                                                    c has parameters u⃗, type T and |ℓ⃗| = |u⃗|
──────────────────────────── Sort                   ─────────────────────────────── Const
Γ ⊢ Sort ℓ : Sort (succ ℓ)                           Γ ⊢ c.{ℓ⃗} : T[u⃗ := ℓ⃗]

Γ ⊢ A : Sort ℓ₁    Γ, x : A ⊢ B : Sort ℓ₂           Γ ⊢ A : Sort ℓ    Γ, x : A ⊢ b : B
────────────────────────────────────────── Pi        ──────────────────────────────────── Lambda
Γ ⊢ (x : A) → B : Sort (imax ℓ₁ ℓ₂)                 Γ ⊢ fun (x : A) => b : (x : A) → B

Γ ⊢ f : (x : A) → B    Γ ⊢ a : A′    Γ ⊢ A ≡ A′
──────────────────────────────────────────────── App
Γ ⊢ f a : B[x := a]

Γ ⊢ T : Sort ℓ    Γ ⊢ v : T′    Γ ⊢ T ≡ T′    Γ, x : T := v ⊢ b : B
──────────────────────────────────────────────────────────────────── Let
Γ ⊢ let x : T := v; b : let x : T := v; B          (the let is dropped when B does not use x)

───────────────────────── Lit
Γ ⊢ ℓ : ℓ.typeName

Γ ⊢ e : S p⃗ i⃗ (after whnf)    S has one constructor mk : (p⃗ : P⃗) → (f₀ : F₀) → … → S p⃗ i⃗    j < n
───────────────────────────────────────────────────────────────────────────────────────────── Proj
Γ ⊢ e.j : Fⱼ[p⃗, e.0, …, e.(j−1)]
```

Side conditions, as in the reference:

- Const: in checking mode, every level's parameters are declared; an unsafe constant is used only
  in unsafe mode, a partial definition never in safe mode.
- Pi and Lambda: a domain is checked before its variable enters scope.
- Proj: `S` is an inductive type with one constructor, applied to exactly its parameters and
  indices. If `S p⃗ i⃗` is a proposition, the projected field and every earlier field that a later
  field depends on must be propositions: data cannot be taken out of a proof.
- Lit: a `Nat` literal is within the configured size bound.
- Terms are closed: a loose bound variable is an error.
- An argument of the form `eagerReduce _ _` has its type compared in eager mode, in which literal
  arithmetic and `Bool.true` reflection also apply to terms with free variables.

`isProposition(t)` holds when `t`'s type reduces to `Sort ℓ` with `ℓ` always zero.

**Inference on nodes.** A term is checked as a program (§4.8) activated in the session: the rules
apply to the node of a thunk (§10.1), one level of its term, whose children are thunks and closures
with types of their own. A variable has its own type: the declared type of a binder opened by
checking, or the type of the local it stands for. Under a λ, Π or `let`, inference opens
consecutive binders with fresh variables at once, entering each closure with its variable. The
type of a λ is the Π over the opened variables of the body's type, as the reference's `mk_pi`
builds it: each domain is its variable's type, and each codomain the type within closed over its
variable (§10.2). The type of a `let` is the body's type under its `let`s again, evaluated: the
body's type closed over each `let`-bound variable, innermost first, and entered with its value. A
`let`-bound variable is therefore never free in the type of the whole `let`, and that type reduces
as a closed term.

**The types of thunks and values** (`Thunk.tpe`, `Thunk.checked`, `Value.tpe`) are those of the
terms they stand for. A thunk's type is inferred from its node, without forcing it; a variable's is
its own; an application's is its head's type instantiated by its arguments; a λ's is found by
inferring its body under a fresh variable. Projections are typed by the rule above, on values:
earlier fields enter the field types as projections of the structure, which are not computed
unless needed. The type of a compound term is the type of its thunk (`Thunk.checked` in checking
mode, `Thunk.tpe` in inferring mode), so a subterm that its program shares is inferred once.

## 8. Reduction

Reduction is on values (§10). Forcing a thunk computes `whnf_core` with cheap projections, which
reduces the head without δ-unfolding:

- β: a λ applied to an argument enters its closure with the argument;
- ζ: a `let` binds its value; a `let`-bound local stands for its value;
- projections of constructor applications of the projected structure (a string literal is first
  expanded to its constructor form);
- ι: recursors (below) and quotients (§12).

Projections are reduced cheaply: the structure is evaluated, not normalized, so that `a.i ≡ b.i`
can be decided by `a ≡ b` before either structure is reduced further. `whnfCoreFull` reduces a
stuck projection through `whnf` of its structure.

`whnf` repeats `whnfCoreFull`, the `Nat` extension (§13) and the unfolding of a head definition or
theorem whose universe arity matches. Theorems unfold at the opaque hint, so conversion unfolds
them after every definition; opaque constants and axioms never unfold.

Recursor reduction (`inductive_reduce_rec`):

1. The major premise is the argument after the parameters, motives, minor premises and indices;
   with fewer arguments the application is stuck.
2. For a K-like recursor, the major premise is replaced by the constructor (applied to the
   parameters of the major's type) when the constructor application's type equals the major's.
3. The major premise is reduced to weak head normal form.
4. A `Nat` literal becomes `Nat.zero` or `Nat.succ` of a literal; a string literal is expanded.
5. Otherwise, structure η when the recursor eliminates into every sort: a major premise that is no
   constructor application, of a non-recursive structure type, becomes
   `mk p⃗ (major.0) … (major.(n−1))`. For a proposition this takes an opaque proof apart: its
   fields are proofs, and the expansion equals the major by proof irrelevance. A proposition that
   eliminates only into `Prop` is not expanded, since its data fields cannot be projected out of
   a proof.
6. The rule of the major's constructor applies: its right-hand side, instantiated with the
   recursor's universe levels, is applied to the parameters, motives and minor premises, then to
   the major's fields (its last `fieldCount` arguments), then to the arguments after the major.

## 9. Conversion

`ValueConversion` decides definitional equality of two values (`isDefEq`), following
`is_def_eq_core` step by step: the order of its steps decides which equalities are found and
whether checking terminates. A value is already what the reference computes before its later
steps, a weak head normal form with cheap projections. Two steps look at the unreduced terms
instead, the quick check on syntax and `Bool.true` reflection; they see them through the nodes of
thunks, and comparisons of arguments, domains and bodies are made on thunks for that reason.

1. **Same terms.** Two thunks or values are equal when they stand for alpha-equivalent terms, as
   the reference's instantiation builds them: `same` (§10.4) compares their nodes without building
   the terms and without forcing anything. A thunk stands for the term of its code with its frame
   in place, so a subterm, the same subterm under more binders, and a value built from the same
   parts are all one term. Structural hashes (`Thunk.hash`, `Value.hash`, consistent with
   `Expr.structuralHash`) decide most comparisons; equal hashes are confirmed by walking both
   sides, deciding each pair of parts once. This is the reference's quick check on syntax: when
   it misses, the comparison goes on to forcing, proof irrelevance and δ, which can repeat work
   at every level of a term that is equal syntactically.
2. **Quick check** on the forced values: the same terms, or a pair proven equal before; two λs
   or two Πs binder by binder (the domains, then both bodies at one fresh variable whose type is
   the right domain, for as long as both bodies are binders of one kind, then the bodies); two
   sorts by level equivalence; two literals by value.
3. **Reflection.** When the right side's unreduced term is `Bool.true` and the left side has no
   free variables, or in eager mode, the sides are equal if `whnf` of the left is `Bool.true`.
4. **Proof irrelevance**, with the types of values (`Value.tpe`, `isProposition`).
5. **Lazy δ**, a loop over pairs of values: `Nat` offsets; the `Nat` extension, when a side is
   a `Nat` computation and neither has free variables, or in eager mode; one δ step. A δ step
   unfolds by `Value.unfolding` (§10.3): the unfolding is glued to its value and computed at most once,
   and nothing is normalized beyond that one step. A projection application against a side that
   unfolds is reduced by `whnfCoreFull` first. Two applications of one definition with a
   regular hint compare their levels and arguments, last to first, before unfolding, unless that
   comparison failed before. Each step ends with the quick check.
6. **Same heads**: the same constant with equivalent levels, the same variable, or projections
   of one field, by lazy δ on their structures and then on the fields as soon as both are
   constructor applications.
7. **`whnfCoreFull`** on both sides; if either changes, the comparison starts over.
8. **Remaining rules**: congruence, whose heads compare as values; η, comparing the λ with
   `fun x => f x`, a closure over the other side `f` (`Closure.etaOf`); structure η, comparing the
   constructor's fields with projections of the other side, delayed; a string literal against
   `String.ofList`; unit-like types. Otherwise the values are not equal.

**Free variables.** Reflection and the `Nat` extension apply only to terms without free variables
(the reference's `has_fvar`), unless in eager mode. A thunk judges this by its node, without
forcing it (`newestVariable`, §10.1): a term has free variables when one of its children has, a
closure when one of its captures has; a `let`-bound variable counts as free, as the reference's
`let` variables do. The reference asks this of the
unreduced left side in reflection and of the reduced sides in lazy δ, and conversion on values
asks the thunk in the first case and the forced value in the second. So `let y := 2; P (y ^ 10)`
does not compute in standard mode, although `y`'s value is known.

**Modes.** The mode belongs to one query, and to the comparisons the query makes itself: of
arguments, domains and bodies, of types in proof irrelevance, η and unit-like types, and of
the sides in lazy δ. The comparisons that evaluation makes, in K-like reduction of a recursor
(§10.2), call `isDefEq` in standard mode, also while an eager query runs. Evaluation, `whnf`
and the types of values therefore do not depend on the mode, and no table has the mode in its
key. The consequence: inside an eager query, a comparison nested in a reduction doesn't get
eager `Nat` arithmetic. A K-like reduction whose major premise has a type such as
`y ^ 10 = 1024`, with `y` a `let`-bound variable, does not happen, where the reference, whose
eager flag holds for every comparison made during the query, performs it (§18).

**Tables.** Pairs proven equal and failed comparisons of arguments are sets of unordered pairs
of terms owned by the session (§17), keyed by the terms themselves as the reference keys them
(`TermPairs`: a pair of `Expr`s is equal to a pair of alpha-equivalent terms in either order, and
hashed by their structural hashes). The terms are those of the thunks and values compared
(`Thunk.term`, `Value.term`, §10.1). As in the reference, a proven pair is recorded as it was
asked, unreduced, and looked up both before the sides are forced and in the quick check on their
values; a failed comparison of arguments is recorded for the two applications compared. An
equality proven once is found again for every thunk or value of the same terms, however they were
built. The sets hold terms, not the thunks or values compared.

## 10. Values (`scalean.kernel.semantic`)

`scalean.kernel.semantic` is the domain sessions check on: *values*, programs (§4.8) evaluated into
weak head normal form, whose parts that are not yet needed stay suspended as *thunks*.

### 10.1 Representation

```scala
enum Value {
  def session: Evaluator
  case Sort(level: Level)(using val session: Evaluator)
  case Pi(name: Name, domain: Thunk, codomain: Closure, info: BinderInfo)(using val session: Evaluator)
  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)(using val session: Evaluator)
  case Lit(literal: Literal)(using val session: Evaluator)
  case Applied(head: Head, arguments: Vector[Thunk])(using val session: Evaluator)
}

enum Head {
  case Free(variable: Variable)
  case Constant(name: Name, levels: List[Level])
  case Projection(structure: Name, field: Int, struct: Thunk)
}

enum Node {
  case Sort(level: Level)
  case Constant(name: Name, levels: List[Level])
  case Lit(literal: Literal)
  case Free(variable: Variable)
  case Application(function: Thunk, argument: Thunk)
  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)
  case Pi(name: Name, domain: Thunk, body: Closure, info: BinderInfo)
  case Let(name: Name, tpe: Thunk, value: Thunk, body: Closure)
  case Projection(structure: Name, field: Int, struct: Thunk)
}

enum Suspension {
  case Delayed(code: Code, frame: Frame)
  case Instantiated(leaf: Leaf, levels: LevelSubstitution)
  case Given(node: Node)
}

sealed abstract class Thunk                            // Thunk.Suspended(suspension), Thunk.Evaluated(force)
final class Frame(slots: Vector[Thunk])
final class Closure(val abstraction: Abstraction, val captures: Vector[Thunk])
final class Variable(val local: Local, val tpe: Thunk, val definition: Option[Thunk])
final class Instance(constant: ConstantInfo, levels: List[Level])
```

- A value belongs to the session that made it (`session`, a parameter outside its pattern fields,
  so that matching and equality see only the value's structure). Its constants mean what they
  mean in that session's environment, which never changes; its weak head normal form, unfolding
  and type are therefore properties of the value, kept in lazy fields (§10.3, §7).
- A value is in weak head normal form without δ: what `whnf_core` computes with cheap
  projections (§8). An `Applied` value is *neutral* when its head is a variable, a stuck
  projection, or a constant whose reduction is stuck; *canonical* when its head is a constructor;
  and *glued* when its head is a definition or theorem: it keeps its rigid form, and its
  unfolding is computed only when asked for.
- A stuck projection keeps its structure as a thunk, so that the value's term is the projection of
  the unreduced structure, as `whnf_core` returns it.
- A *node* is one level of the term a thunk or value stands for, its children the thunks and
  closures that evaluation uses. It mirrors `Expr` without bound variables: inside a closure a
  bound variable is code, and outside one it has been replaced by its thunk. A value's node reads
  a spine as nested binary applications, as `Expr` has them.
- A *thunk* is call-by-need. A suspended thunk is made from a suspension: code in a frame, a leaf
  of a program at universe levels, or a node known at once (a variable, a projection that
  reduction or conversion takes). Its node is computed from the suspension once, when first asked
  for, and its value is the evaluation of that node, once, when first forced; evaluation and
  identity see the same children. The node is the suspension's only reader, so the thunk drops the
  suspension once the node is made: a thunk that has been looked at no longer holds its frame. An
  evaluated thunk holds a value computed elsewhere: a reduct put back into a spine, a reduced side
  of a comparison. A thunk also keeps the types of its term, inferred and checked (§7).
- A *frame* is one activation of code (§4.8): a program's root frame holds its leaves, a
  closure's frame its captures and then its argument, and each share met on the way binds the next
  slot. No frame refers to another.
- A *closure* is an abstraction closed over exactly the thunks its body reads (`captures`), with no
  link to the frame it was closed in. Entering it with an argument makes the frame of its body.
- A `Variable` is a local of the checking context, with its type and, for a `let`, its
  definition, as thunks. Variables are equal iff their locals are. A local met as a leaf is made a
  variable whose type and definition are the local's own programs, activated in the session. A
  binder opened on values gets a fresh local of the declaration's `LocalSupply`, so that its locals
  are unique within the declaration like every other; its variable keeps the domain's thunk, and
  the local's syntactic type is the domain's term (and its value the definition's, for a
  `let`), built when the local is made. The local holds no value, so the terms that mention it,
  such as the keys of the conversion's tables (§9), keep none alive.
- An `Instance` is a constant at universe levels as one session sees it: its type, the value
  δ-reduction unfolds it to, and the right-hand sides of its recursor rules, each activated from
  the constant's programs at those levels and evaluated once, when first needed.

Values identify variables by their locals, which are unique within a declaration, rather than by
de Bruijn levels, so that a value and its term mean the same in every scope: a table keyed by the
term of a value is valid wherever the value occurs.

**What a thunk or value knows about its term** is computed from its node, out of what its
children know about theirs, and kept in a lazy field: each costs one level per thunk, and a shared
part is visited once.

- `hash`: the structural hash of the term, as `Expr.structuralHash` gives it. A closure's is the
  hash of its body as a term with the binder's variable `#0`, read from its abstraction's code
  with the hashes of its captures (`Program.Reading`, §4.8), without building the term.
- `newestVariable`: the free variable of the term that was opened last, if the term has one;
  `hasFreeVariables` asks whether it has. A `let`-bound variable counts as free.
- `term`: the term itself, its variables as their locals; a closure's body is read from its code
  with the terms of its captures. Terms are built for error messages, for the inductive module
  (§7), for the type and value of a fresh local, when it is made, and as the keys of the
  conversion's tables (§9).

### 10.2 Evaluation

An `Evaluator` is the evaluation part of one session: an environment, the configuration, the
declaration's locals, and the session's `Judgements`: the types that values and thunks keep, and
definitional equality, which K-like reduction and structure η need.

```text
activate(P, σ)              = delay(P.body, [leaf₀ σ, …, leafₙ σ])            each leaf a suspended thunk
delay(slot i, φ)            = φ(i)
delay(c, φ)                 = Suspended(Delayed(c, φ))
node(slot i, φ)             = node(φ(i))
node(f a, φ)                = Application(delay(f, φ), delay(a, φ))
node(fun x : A => β, φ)     = Lambda(x, delay(A, φ), close(β, φ))             Π and let likewise
node(e.i, φ)                = Projection(S, i, delay(e, φ))
node(share v; c, φ)         = node(c, φ :+ delay(v, φ))
close(β, φ)                 = Closure(β, β.captures delayed in φ)

evaluate(Sort ℓ)            = Sort(ℓ)
evaluate(c.{ℓ⃗})             = Applied(Constant(c, ℓ⃗), [])                     no δ
evaluate(x)                 = Applied(Free(x), []), or force(definition) for a let-bound x   ζ
evaluate(Application(f, a)) = apply(force(f), a)
evaluate(Lambda(x, A, κ))   = Lambda(x, A, κ)                                  Π likewise
evaluate(Let(x, T, v, κ))   = instance(κ, v)                                   ζ
evaluate(Projection(S, i, s)) = project(s, S, i)

instance(Closure(β, κ⃗), a)      = the value of β.body in the frame κ⃗ :+ a
apply(Lambda(_, _, κ), a)       = instance(κ, a)                                β
apply(Applied(h, a⃗), a)         = Applied(h, a⃗ :+ a), reduced by ι once its major premise is supplied
project(s, S, i)                = the field if s is a constructor application of S (a string literal
                                  counts as its constructor form), otherwise Applied(Projection(S, i, s), [])
```

A term is checked as its program activated in the session: the program's leaves are instantiated
at universe levels (the declaration's own parameters, or the levels of an occurrence of a
constant) and become the root frame. Sharing is in the code: a subterm that a program shares is
one slot of one frame, so it is one thunk, evaluated at most once, and making a thunk looks
nothing up. A constant's type, its unfolding and its recursor rules are activated through its
`Instance` (§17), so that each is evaluated once per session and levels, however often the
constant occurs.

**Closures from values.** A value is closed over a variable (`Closure.over`) into a closure whose
code reads the argument where the value reads the variable: entered with an argument, it gives the
value with the argument for the variable, the parts that mention the variable evaluated again. A
part mentions the variable when its newest free variable is that variable or a newer one; it
becomes code that builds it again from its children, and a closure within it keeps its own code,
its captures made in the new frame. Every other part is captured as it is, evaluated or not. A
part met more than once is bound once by a share, so closing visits each part that mentions the
variable once. The types of λ and `let` (§7) are built this way, without reading a value back.

ι follows `inductive_reduce_rec` (§8): when an application of a recursor receives its major
premise, the major's constructor form is found by K-like reduction, `whnf`, the constructor
forms of literals and structure η (when the recursor eliminates into every sort), and the rule
of its constructor applies. A quotient eliminator reduces once its quotient value is supplied
and reduces to `Quot.mk r a`. Reduction depends only on the major premise, so an application
that does not reduce when it is supplied never does.

Evaluation assumes well-typed input, as the reductions of §8 do. A non-function in function
position is a violated invariant.

### 10.3 Weak head normalization

- `whnfCoreFull(v)` reduces a stuck projection through `whnf` of its structure, repeatedly.
- `v.unfolding` is the δ-unfolding of a constant application whose head unfolds at the levels it
  is given (§5): the value of the constant's instance at those levels, applied to the arguments.
- `v.whnf` repeats `whnfCoreFull`, then the `Nat` extension (§13), then the unfolding, in a loop.
  A core (`whnfCoreFull(v)`) that takes neither a `Nat` nor a δ step is its own normal form. The
  normal form of any other core is remembered by the session under the core's term
  (`normalForms`, keyed by `TermKey`: the hash, then `same`, §10.4), as the reference remembers the
  results of `whnf` by term. Equal terms built at different places, by different code or by
  reduction, are different values: without the table each would be reduced again, exponentially
  often along a chain of definitions that each use an argument at two places. Only the core asked
  for is remembered; each value unfolded on the way keeps its unfolding, and the value asked for
  keeps its normal form.

### 10.4 Identity

Two thunks or values are the *same* (`same`, in `Identity`) when they stand for alpha-equivalent
unreduced terms: the reference's quick check on syntax (§9). The comparison walks both sides node
by node and forces nothing. The same object stands for the same term, and terms whose hashes
differ are different, so most comparisons end at the first level. Two closures of one abstraction
are the same when their captures are, since the abstraction reads every capture; closures of
different abstractions are entered with one fresh variable and their bodies compared. One
comparison remembers the pairs of thunks and of closures it has passed, so that a part shared on
both sides is compared once rather than once per path.

The term of a value's `whnf` has the shape of the reference's `whnf`: a reduced head over
unreduced, instantiated arguments, since a value's arguments are thunks, which stand for their
unreduced terms.

## 11. Declarations

Common checks (`check_constant_val`): the name is fresh, the level parameters are distinct, and
the type is a closed term whose type is a sort. Values are closed terms as well.

- Axiom: checked in unsafe mode iff the axiom is unsafe.
- Definition: a safe or partial one has its value checked against its type in the environment
  without it; an unsafe one in the environment extended by itself (unsafe definitions may recurse).
- Theorem: the type is a proposition; the value as for a safe definition.
- Opaque: the value checked in safe mode, as the reference does.
- Mutual definitions: unsafe or partial only, with equal safety and level parameters and distinct
  names; all types first, then all values in the environment extended by the block.

### 11.1 Inductive declarations

Following `add_inductive`, `elim_nested_inductive_fn` and `add_inductive_fn`, in their order:

1. **Syntactic checks.** The block is not empty and its universe parameters are distinct. Types
   and constructor types are closed, mention no constant or projection under `_nested`, and use
   the block's types only applied to the block's universe parameters and to exactly its
   parameters (the bound variables at the parameter positions); an occurrence applied to more
   arguments is searched further, so that its indices are checked too.
2. **Nested elimination.** An occurrence `I D⃗ i⃗` in a constructor type, where `I` is an inductive
   type of the environment and its parameter arguments `D⃗` mention a type of the block (and no
   loose bound variable), is replaced by `_nested.I_k A⃗ i⃗`, `A⃗` being the constructor's
   parameters. Every type of `I`'s mutual block is added, specialised to `D⃗`, as an auxiliary
   type named `_nested.J_k` with the first `k` (counting across the declaration) that the
   environment does not declare; equal occurrences share them. The auxiliary types' constructors
   are processed in turn until no nested occurrence remains. Per constructor, occurrences are
   collected top-down, registered in that order and replaced, so the auxiliary types are named and
   ordered as in the reference; the order fixes the order of motives and minor premises.
3. **Types.** Each type is well typed; in weak head normal form, all start with the same
   parameters and end in equivalent universes. The types are then declared.
4. **Constructors**, checked with the types declared: parameters equal the block's; each field's
   sort is at most the result universe unless the types are propositions; strict positivity
   (after `whnf`, a block type occurs only as the result of a Π whose domains do not mention block
   types); the result is a block type applied to the parameters and to indices that do not
   mention block types. The constructors are then declared.
5. **Elimination universe.** Only `Prop` if the result universe can be zero and the block is
   mutual, has several constructors, or has one constructor with a field that is not a
   proposition and does not occur in the result type's arguments; otherwise the fresh parameter
   `u` (or `u_1`, `u_2`, … if taken). The recursor is K-like when the block is one proposition with
   one constructor without fields.
6. **Recursors.** Motives, minor premises (fields, then induction hypotheses for recursive fields,
   abstracted over the field's Π telescope), recursor types
   `(p⃗) → (motives) → (minors) → (i⃗) → (t : T p⃗ i⃗) → motive i⃗ t`, and rules
   `fun p⃗ motives minors fields => minor fields ihs`, each induction hypothesis being
   `fun x⃗ => rec p⃗ motives minors j⃗ (field x⃗)`. Binder domains go through
   `consumeTypeAnnotations`.
7. **Checks of the result.** Recursor types type check, and every rule preserves types:
   `rec p⃗ motives minors j⃗ (c p⃗ f⃗)` and its weak head normal form have equal types.
8. **Restoration** (nested blocks): in the derived constants, auxiliary types and their
   constructors become the nested occurrences again, instantiated with the constant's own
   parameter binders; auxiliary recursors are renamed `T.rec_1`, `T.rec_2`, … after the block's
   first type; `all` lists the declared types; the nested occurrences `I D⃗` are type checked,
   since `D⃗` occurs in no constant of the auxiliary block; the restored constructors, recursor
   types and rules are checked again.

Every name a phase declares must be fresh in the environment extended by the phases before it.

## 12. Quotients (`scalean.kernel.quotient`)

The quotient declaration requires `Eq` to be an inductive type with one universe parameter and one
constructor, typed `{α : Sort u} → α → α → Prop` and `{α : Sort u} → (a : α) → Eq a a`. It adds:

```text
Quot.{u}        : {α : Sort u} → (α → α → Prop) → Sort u
Quot.mk.{u}     : {α : Sort u} → (r : α → α → Prop) → α → Quot r
Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
                    (∀ a b, r a b → f a = f b) → Quot r → β
Quot.ind.{u}    : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
                    (∀ a, β (Quot.mk r a)) → ∀ q, β q
```

`Quot.lift f h q x⃗` reduces to `f a x⃗` and `Quot.ind h q x⃗` to `h a x⃗` when `q` reduces to
`Quot.mk r a`.

## 13. Literal extensions

**Nat.** A `Nat` literal relates to `Nat.zero` and `Nat.succ` through its constructor form (§4.5)
and through offsets in conversion (§9). `whnf` evaluates `Nat.succ` and the operations
`add sub mul div mod gcd beq ble land lor xor shiftLeft shiftRight pow` when their arguments
reduce to literals; `beq` and `ble` yield `Bool.true` or `Bool.false`. Each operation is a case of
`NatOperation`, which owns its semantics.

**Size bound.** Literals are bounded by `KernelConfig.natLiteralByteLimit`: a literal entering
inference, and every computed result, must fit. For `pow` and `shiftLeft`, whose results can be
vastly larger than their arguments, the size of the result follows from the sizes of the
arguments, and an evaluation whose result would not fit is refused before it starts. Reaching the
bound is `ResourceLimitExceeded`.

**String.** A string literal has type `String`; its constructor form (§4.5) is used for
projections, recursor major premises, and conversion against `String.ofList` applications.

**Prelude.** As in the reference kernel, the constants named in `KnownNames` are assumed to be
Lean's prelude constants; the extensions do not re-verify their definitions.

## 14. Sources (`scalean.source`, `scalean.source.ndjson`)

```scala
enum SourceDeclaration {
  case Constant(constant: ConstantInfo)
  case InductiveBlock(types: Vector[ConstantInfo.Inductive], constructors: Vector[ConstantInfo.Constructor],
    recursors: Vector[ConstantInfo.Recursor])
}

trait DeclarationSource {
  def fold[S, E](initial: S)(step: (S, SourceDeclaration) => Result[S, E]): Result[(Provenance, S), E | SourceError]
}

enum SourceError {
  case Unreadable(detail: String)
  case UnsupportedFormat(version: String)
  case Invalid(problem: InputProblem)
}
```

A source yields the exported constants, grouped into declarations, in dependency order, and with
a completed fold its `Provenance` (the producer and Lean version it records). It owns syntax,
framing and reference resolution: every term it yields is complete, every name and level
resolved. It neither type checks nor decides which constants are derivable; an `InductiveBlock`
carries a mutual block as the producing environment held it, derived constants included. The fold
stops at the first failure, keeping the source's errors and the step's apart. What is wrong with
a source's content is an `InputProblem` of that source, which describes itself in the source's own
terms. The replay and the kernel never see the input format, so another source only implements
`DeclarationSource` and its own problems.

**NDJSON.** `NdjsonSource` implements format version 3.1.0 of lean4export. Each line is one JSON
value:

1. uPickle decodes the line into `ExportLine`, a record with an optional index (`in`, `il`,
   `ie`) and one optional field per record kind, using derived readers (`ExportJson`):
   unexpected fields are errors except in the informational metadata and in the payload of
   `mdata` annotations, and numbers are read only from JSON integers, as the format writes them.
   Enumerated fields decode into wire enums. `hints` is a string or an object; a reader chooses
   by the kind of JSON value between the derived readers of the two forms.
2. Validation turns the line into an `ExportRecord`: the metadata, an entry of one table, or a
   declaration, with exactly one payload, the index of the table it defines (if any), indices and
   counts in range, and ASCII decimal numerals. The first record is the metadata, given once, with
   the supported format version.
3. Resolution looks the record's references up in the tables of the lines before it: immutable
   tables from index to name, level and expression (`IndexTable`), extended by entry records and
   threaded through the fold. Name 0 is the anonymous name and level 0 is `zero`; every other index
   is defined once and before use, in any order and with gaps. A table takes a few bytes per index
   defined in increasing order, as exports define them, and more for an index defined before an
   index below it, until that one is defined. Expressions refer to the tables' values, so resolved
   terms share as the export does.

`mdata` annotations and the `nondep` flag of `let` have no meaning for checking and are dropped.

## 15. Replay (`scalean.replay`)

A replay admits a source's declarations and returns a summary or the first failure. It checks
several declarations at once; its result is that of admitting them one by one in source order.

### 15.1 Nodes

`ReplayReader` folds the source into *nodes*, one per admission, numbered by their *position* in
the order a sequential replay makes the admissions:

- an axiom, safe definition, theorem or opaque constant becomes the corresponding declaration;
  unsafe and partial definitions, which may refer to each other, are buffered until every
  definition their `all` lists has been read, and then become one mutual declaration in that
  order;
- the first quotient constant declares the quotient package, and each quotient constant must
  equal the canonical constant of its name;
- an inductive block becomes a declaration built from its types (level parameters, parameter
  count and safety of the first type) and the constructors each type lists, each exported
  constructor used exactly once; after admission, every exported constant of the block must equal
  the admitted constant of the same name, and every admitted constant must be exported;
- constructors, recursors and inductive types outside a block are rejected, as is a source that
  ends inside a mutual block: a problem of the declaration stream is a node that fails where the
  problem is found.

The reader appends each node's exported constants to an `EnvironmentHistory` (§5); the node at
position `p` is checked in `before(p)`. Its *dependencies* are the positions of the nodes that
declare the constants its terms mention (`Expr.references`: constants, projected structures, and
the constants that literals stand for, §4.5), and for the quotient declaration those of `Eq`.
Dependencies precede their node, so the nodes form a DAG in source order, each mutual block being
one node.

### 15.2 Schedule

`Schedule` is an immutable state that three events advance: a node read, the outcome of a check,
and the end of the source. Each event yields the next state and the nodes to start.

- `DependencyGraph` counts each node's unverified dependencies (Kahn's algorithm, fed in position
  order). A node is ready when its count is zero; ready nodes start lowest position first while
  fewer than `jobs` run.
- A failure is known as soon as some node fails. Nothing after the lowest known failure starts,
  and reading stops.
- The conclusion is that failure once every node before it is verified, or acceptance once the
  source has ended and every node is verified.

Each event costs time proportional to the dependencies it adds or resolves, so a replay is linear
in its nodes and dependencies.

### 15.3 Determinism

A check is a deterministic function of its node and the environment before it. When every node
before position F is valid, the exported constants before each of them are the admitted ones, so
each such node sees the environment of a sequential replay and reaches the same outcome. A replay
therefore reports the same first failure, or the same summary, for any number of jobs and any
order in which checks finish. Reached resource bounds (declines) are such outcomes too, and so is
an exhausted stack, which is per thread.

Memory is the exception: every running check shares it. A check that exhausts it while others
run is not concluded; from then on nodes run one at a time, and it runs again alone.

### 15.4 Threads

The calling thread reads the source, advances the schedule and starts checks; `jobs` worker
threads, each with the configured stack size, run them. A check receives only immutable values,
its task and the environment before it, and returns its outcome through one queue: the only state
the threads share. Checks still running at the conclusion are waited for before the replay
returns. Reading overlaps checking, and the source's tables are dropped when its fold ends.

`ReplayError` keeps causes apart: a kernel error with its declaration, a derived constant that
differs (with the differing fields), a derived constant that is unexpected or missing, a
non-canonical quotient constant, a problem of the declaration stream, or a check that threw (it
exhausted the memory or its stack, or broke an invariant) with the declaration it checked.

## 16. Command line (`scalean.cli`)

```text
scalean-kernel [--nat-literal-limit BYTES] [--stack-size BYTES] [--jobs N] [--verbose] FILE|-
```

| Verdict | Exit code |
|---|---|
| accepted | 0 |
| rejected: a kernel or replay error, or an invalid export | 1 |
| declined: an unsupported format version or a reached resource bound | 2 |
| error: a violated internal invariant or exhausted memory or stack, with the declaration being checked | 3 |

An invalid command line exits with 64, distinct from every verdict, after its problem and a hint
on standard error; `--help` prints the usage text and exits with 0. picocli parses the command line
from a model of its options that each parse builds (`CommandLine.parse`), so no class of the
program is inspected by reflection, and parsing only returns what the command line asks for: the
program prints and exits.

The verdict is printed on standard output, diagnostics on standard error. Checking recurses as deep
as the terms are nested, so each checking thread, and the thread reading the export, has the stack
size the options give. `--jobs` sets how many declarations are checked at once, by default the
number of processors; the verdict does not depend on it (§15.3).

## 17. Memoization

Memoization exists only because terms are DAGs (§2). A cache is either a lazy field or a table.

- A lazy field of an immutable object holds a value fully determined by that object's own
  immutable data. Its meaning lasts as long as the object, wherever it is read, so it holds
  nothing that a computation could make stale.
- A table holds what also depends on something outside its key: the environment of a session, the
  substitution of one traversal, the second object of a pair. It belongs to the computation that
  fixes that context and is dropped with it. Its keys capture everything the memoized function
  reads; the function is deterministic, and entries are never changed.

Every table belongs to one thread; the threads of a replay share only immutable values (§15.4).
No table is global, no object is pooled, and no `object` holds mutable state.

**Terms and programs.** These are shared by every computation. The derived properties of a node
(§4.6) are not memoized: they are part of the node's data, computed when it is made.

| Memoized | Owner and lifetime | Key | Why it is valid |
|---|---|---|---|
| traversal results (§4.6) | one traversal (`NodeMemo`) | node and binder depth | a rewrite of a node depends only on the node and the depth |
| alpha-equivalence | one comparison (`NodePairMemo`) | pair of nodes | equality of two nodes depends only on the nodes |
| programs of constants and locals (§4.8) | lazy fields (`ConstantVal.typeProgram`, `Unfolding.program`, `RecursorRule.program`, `Local.typeProgram`, `Local.valueProgram`) | — | a program is a function of its term, which the owner holds and never changes |
| outlines of open nodes: loose bound variables and shape hash (§4.8) | one compilation | node, by identity | they are a function of the node alone |
| meanings and binders of one compilation (§4.8) | one compilation | node and its home (the innermost scope it mentions); binder up to the renumbering of its loose variables, with the scopes they refer to | a subterm's meaning depends only on the node and the scopes its loose variables refer to |
| equivalence of binder bodies up to loose renaming | one comparison of two binders in one compilation (`NodePairMemo`) | pair of nodes and binder depth | it depends only on the nodes, the depth and the loose variables of the two roots, fixed for the comparison |
| terms and hashes of slots read back (`Program.Reading`) | one reading of a program or an abstraction | code, frame, and depth from the start of the frame's code | a frame's entries are relative to the start of its code, so the code, the frame and that depth determine the term |
| frames of one reading (`Program.Reading`) | one reading of a program or an abstraction | frame and the code of a share bound in it; abstraction and its captures relative to the start of its body (a variable by its index there, code in another frame by the binders between the two starts) | they determine the frame's entries |

**Values** (§10). A value or thunk belongs to the session that made it (`session`), and means what
it means in that session's environment, which never changes. What the object and its session
determine is a lazy field of the object; what is keyed by data that no single object owns is a
table of the session, dropped with it.

| Memoized | Owner and lifetime | Key | Why it is valid |
|---|---|---|---|
| node and forced value (`Thunk.node`, `Thunk.force`) | lazy fields of the thunk | — | call-by-need: computed once, by the thunk's session, from its immutable suspension, which is dropped once the node is made |
| inferred and checked type (`Thunk.tpe`, `Thunk.checked`) | lazy fields of the thunk | — | inference reads only the thunk's node, what its children keep, and the session's environment, safety and universe parameters |
| weak head normal form, unfolding, type (`Value.whnf`, `Value.unfolding`, `Value.tpe`) | lazy fields of the value | — | functions of the value's parts in its session's environment; no mode enters them (§9) |
| hash, newest free variable, term (`Thunk.hash`, `newestVariable`, `term`; the same of `Value` and `Closure`) | lazy fields | — | functions of the node, or of a closure's code and captures, built from what the children keep |
| the pairs one identity comparison has passed (§10.4) | one comparison | pair of thunks or of closures, by identity | thunks and closures never change; a pair met again holds, since a failure ends the comparison |
| the captures, readers and shares of one closing of a value over a variable (§10.2) | one closing | part, by identity | the parts of a value never change, and whether a part mentions the variable is a property of the part |
| a constant at universe levels (`Instance`: its type, value and recursor rules, lazy fields) | the session (`instances`) | constant and levels | an instance depends only on these and the session's environment; a head is made at each occurrence, so no object of the environment stands for a constant at given levels, and without one owner a constant's value would be evaluated again at every unfolding |
| proven equalities (`provenEqual`) | the session | unordered pair of terms (`TermPairs`, pairs of `Expr`) | an equality depends only on the terms and the session's environment; a pair has no owner object |
| failed argument comparisons in lazy δ (`unequalArguments`) | the session | unordered pair of terms (`TermPairs`, pairs of `Expr`) | only skips repeating a comparison that failed |
| weak head normal forms of cores that take a `Nat` or δ step (`normalForms`, §10.3) | the session | the core's term (`TermKey`: hash, then `same`) | a normal form depends only on the term and the session's environment; equal terms built at different places have no owner object |

A variable is made each time a session meets a local as a leaf of a program; its type and
definition are the local's programs, activated in the session, and variables are equal iff their
locals are, so no table of variables is needed.

The quotient package's signatures are built once, with locals of a supply that is not kept; the
shapes of `Eq` and `Eq.refl` it checks are built with a supply of their own check.

Eager reduction (§7) is part of no key: the mode belongs to one conversion query only (§9), and
evaluation, `whnf` and the types of values do not depend on it.

## 18. Deviations from the reference

| Area | Reference (v4.35) | scalean-kernel | Effect |
|---|---|---|---|
| Level order | normal forms compared syntactically | complete decision procedure (§4.4) | accepts more valid declarations |
| Structure η in ι-reduction | no proposition is expanded | proofs of propositions that eliminate into every sort are expanded (§8), as later reference versions do | accepts more valid declarations: `casesOn` built from the recursor computes on opaque proofs |
| Derived constants | constructors and recursors compared | also inductive types and quotient constants | stricter |
| `pow`, `shiftLeft` on literals | refused when the second argument exceeds 32 bits | refused only when the result exceeds the size bound | accepts more |
| Resource bounds | an error, that is a rejection | a decline | the verdict does not claim invalidity |
| `mdata`, `let` non-dependence | kept in terms | dropped when reading | none for checking |
| Eager reduction | the flag holds for every comparison made while the type of an `eagerReduce` argument is compared, including those of K-like reduction | only the comparisons of the query itself (§9); reduction compares in standard mode | a K-like reduction inside an eager query does not get eager `Nat` arithmetic; reducts never depend on the mode |
| Conversion | the structures of two projections enter lazy δ unreduced; a chain of binders ends at the first body that is no binder syntactically; a body that does not depend on its binder is instantiated with a placeholder | values are weak head normal forms with cheap projections, so structures enter lazy δ reduced, and a chain continues through bodies that reduce to binders; every binder is opened with a variable | the same rules apply, to the reduced terms |
| Types of λ and `let` | the body's type with `cheap_beta_reduce` | the body's type as a value (§7), whose head is in weak head normal form without δ | none for checking; such types are compared only by conversion |
| Reduction caches | `whnf_core` and `whnf` results by term, for every input but the trivial ones | evaluation is shared by call-by-need within programs; `whnf` results by term only for cores that take a `Nat` or δ step (§10.3) | none for verdicts |
| Terms in errors | the terms the reference's checker builds | the terms of values (§10.1): instantiated, with the head reduced where evaluation reduced it | none for verdicts |
