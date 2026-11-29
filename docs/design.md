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
remembers its result per node and binder depth, and a comparison per pair of nodes; a checking
session remembers what it has inferred, reduced and proven equal.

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
| `scalean.util` | `Result`, `Memo`, `MemoSet`, `IdentityKey`, `UnorderedPair`, `Duplicates` | — |
| `scalean.kernel.term` | Names, natural numbers, levels, literals, terms and their operations | `util` |
| `scalean.kernel.environment` | Constants, declarations, the environment | `kernel.term` |
| `scalean.kernel.contract` | What every kernel operation shares: `Admission`, `Admissibility`, `KernelError`, `KernelConfig`, `KernelScope` | `kernel.environment`, `kernel.term`, `util` |
| `scalean.kernel.quotient` | The quotient package | `kernel.contract`, `kernel.environment` |
| `scalean.kernel.semantic` | Values: evaluation, weak head normalization, readback and syntactic equality; the `Nat` operations | `kernel.quotient`, `kernel.contract`, `kernel.environment` |
| `scalean.kernel.typing` | Checking sessions on terms and on values: inference, reduction, conversion, literal extensions | `kernel.semantic`, `kernel.quotient`, `kernel.contract`, `kernel.environment` |
| `scalean.kernel.inductive` | Inductive declarations and their recursors | `kernel.typing` |
| `scalean.kernel` | `Kernel`: admission of declarations | `kernel.inductive`, `kernel.typing`, `kernel.quotient` |
| `scalean.source` | The input contract: `DeclarationSource`, `SourceDeclaration`, `Provenance`, `SourceError`, `InputProblem` | `kernel.environment` |
| `scalean.source.ndjson` | lean4export NDJSON exports as a declaration source | `source`, jsoniter-scala |
| `scalean.replay` | Admits a source's declarations, several at once, and verifies the derived ones | `kernel`, `source` |
| `scalean.cli` | Command line, verdicts, exit codes, diagnostics | `replay`, `source.ndjson`, scopt |

### 3.2 Data flow

```text
NDJSON line ─jsoniter-scala─▶ ExportLine ─validate─▶ ExportRecord ─resolve─▶ SourceDeclaration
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

Structural equality. Operations: `str`, `num`, `isPrefixOf`, `replacePrefix`, `append`, and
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
forms.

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
closed, so locals never outlive their declaration.

**Derived properties.** Each node defines, by structural recursion and computed once per node:

- `looseBVarRange`: one more than the largest loose bound-variable index, zero for a closed term;
- `looseBVars`: the set of loose bound-variable indices that occur;
- `hasFreeVariables`, `hasLevelParams`;
- `structuralHash`, a 64-bit hash consistent with equality. Along a chain of applications each
  node's hash is one fixed function of the hash below it, and an iterated b-bit function repeats
  after about 2^(b/2) steps; past that point every node collides with an earlier one and equality
  checks walk the chain. 64 bits put that point beyond any term that fits in memory. The hash is
  built node by node by `StructuralHash`, so that whatever stands for a term in another
  representation (a value, a term over an environment) can hash as that term;
- `shapeHash`, the same hash with every bound variable counted alike, consistent with
  `LooseRenaming`: alpha-equivalence up to an order-preserving renumbering of the loose bound
  variables, under which a term and the same term under more binders are equivalent.

**Equality is alpha-equivalence**: structure with binder names and binder information ignored, as
in Lean's `Expr.eqv`. One comparison decides each pair of nodes once.

**Binding.** `instantiate`, `instantiateReversed`, `abstractOver`, `liftLooseBVars`,
`lowerLooseBVars`, `instantiateLevelParams` and `rewrite` are one traversal: a rule decides a
subterm outright or lets the traversal descend into it. A subterm without the variables the
operation touches (by the derived properties) is its own result; a node reached again at the same
binder depth reuses its result; a node whose children are unchanged is kept. `Expr.pis` and
`Expr.lambdas` close a telescope of locals with binders; a `let`-bound local becomes a `let`.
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

A `TypeChecker` is one session: an environment snapshot, the universe parameters checked terms may
mention, a safety mode, the configuration, the local supply, the failure scope, and its memo
tables (§17). A session serves one declaration, or one phase of an inductive declaration, since
each phase sees a different environment. Its three parts, inference, reduction (§8) and
conversion (§9), are parts of one object because they call each other.

Inference (`infer_type_core`) runs in a checking mode, which verifies every premise, or an
inferring mode, which trusts that the term is well typed and only computes its type. Writing `Γ`
for the locals in scope:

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
- Pi and Lambda: a domain is checked before its local enters scope; a Lambda's type is cheaply
  β-reduced (`cheap_beta_reduce`).
- Proj: `S` is an inductive type with one constructor, applied to exactly its parameters and
  indices. If `S p⃗ i⃗` is a proposition, the projected field and every earlier field that a later
  field depends on must be propositions: data cannot be taken out of a proof.
- Lit: a `Nat` literal is within the configured size bound.
- Terms are closed: a loose bound variable is an error.
- An argument of the form `eagerReduce _ _` has its type compared in eager mode, in which literal
  arithmetic and `Bool.true` reflection also apply to terms with free variables.

`isProposition(t)` holds when `t`'s type reduces to `Sort ℓ` with `ℓ` always zero.

## 8. Reduction

`whnfCore` (`whnf_core`) reduces the head without δ-unfolding:

- β: a λ applied to arguments consumes as many arguments as it has leading λs;
- ζ: a `let` substitutes its value; a `let`-bound local reduces to its value;
- projections of constructor applications of the projected structure (a string literal is first
  expanded to its constructor form);
- ι: recursors (below) and quotients (§12).

In conversion, projections are reduced cheaply: the structure is reduced with `whnfCore`, not
`whnf`, so that `a.i ≡ b.i` can be decided by `a ≡ b` before either structure is evaluated.

`whnf` repeats `whnfCore`, the `Nat` extension (§13) and the unfolding of a head definition or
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

`isDefEq(t, s)` follows `is_def_eq_core`:

1. Quick check: alpha-equivalent or previously proven equal; two λs or two Πs compare binder by
   binder (domains only when they differ), then their bodies under shared fresh locals; two sorts
   compare their levels for equivalence; two literals compare their values.
2. `Bool.true` reflection: if `t` has no free variables (or in eager mode) and `s` is
   `Bool.true`, `t` is equal when its `whnf` is `Bool.true`.
3. Both sides go through `whnfCore` with cheap projections; if either changed, the quick check is
   repeated.
4. Proof irrelevance: if the type of `t` is a proposition, the answer is whether the two types are
   equal, positive or negative.
5. Lazy delta reduction, a loop over states of the two sides:
   - `Nat` offsets: `zero` against `zero`, and `succ`/positive literal against `succ`/positive
     literal by their predecessors;
   - on terms without free variables (or in eager mode), the `Nat` extension on either side;
   - one δ step: if one side unfolds and the other is a projection application that `whnfCore`
     reduces, the projection is reduced; otherwise the side that unfolds does; if both do,
     `ReducibilityHints.unfoldingOrder` decides, and two applications of the same definition with
     a regular hint (never a theorem) first compare their levels and arguments, last to first,
     unless that comparison already failed. Each step ends with `whnfCore` (cheap projections) and
     the quick check.
6. The same constant with equivalent levels, the same local, or two projections of the same field
   whose structures are equal by lazy delta (projecting as soon as both are constructor
   applications).
7. `whnfCore` with full projections; if either side changed, start over.
8. Congruence of applications; η (a λ against a non-λ whose type is a Π); structure η (a fully
   applied structure constructor against a term of the same type, field by field); a string
   literal against a `String.ofList` application; unit-like types (a non-recursive structure whose
   constructor has no fields, so that equal types suffice). Otherwise the terms are not equal.

## 10. Values (`scalean.kernel.semantic`)

The sessions of §7–9 reduce terms. `scalean.kernel.semantic` performs the same reductions on
*values*: terms evaluated into weak head normal form, whose parts that are not yet needed stay
suspended.

### 10.1 Representation

```scala
enum Value {
  case Sort(level: Level)
  case Pi(name: Name, domain: Thunk, codomain: Closure, info: BinderInfo)
  case Lambda(name: Name, domain: Thunk, body: Closure, info: BinderInfo)
  case Lit(literal: Literal)
  case Applied(head: Head, arguments: Vector[Thunk])
}

enum Head {
  case Free(variable: Variable)
  case Constant(name: Name, levels: List[Level])
  case Projection(structure: Name, field: Int, struct: Thunk)
}

enum Closure { case Body(env: Env, term: Expr) }
enum Entry { case Untyped(value: Thunk); case Typed(value: Thunk, tpe: Thunk) }
enum Origin { case Delayed(env: Env, term: Expr); case Ready(value: Value); case Defined(variable: Variable) }
```

- A value is in weak head normal form without δ: what `whnf_core` computes with cheap
  projections (§8). An `Applied` value is *neutral* when its head is a variable, a stuck
  projection, or a constant whose reduction is stuck; *canonical* when its head is a constructor;
  and *glued* when its head is a definition or theorem: it keeps its rigid form, and its
  unfolding is computed only when asked for.
- A stuck projection keeps its structure as a thunk, so that readback shows the projection of the
  unreduced structure, as `whnf_core` returns it.
- A `Thunk` is call-by-need: its value is computed once, when first forced. It keeps its origin:
  a term in an environment, a value that needed no computation, or a `let`-bound variable, whose
  forcing is ζ.
- An `Env` holds the instantiation of universe parameters and the entries of the bound
  variables, the entry of `#0` last, in a persistent vector. An entry made by β or ζ is
  `Untyped`; one made by checking also holds the declared type.
- A `Variable` is a local of the checking context, with its type and, for a `let`, its
  definition, as thunks. An evaluator makes one variable per local; variables are equal iff their
  locals are. A binder opened on values gets a fresh local of the declaration's `LocalSupply`,
  whose syntactic type is the read-back domain, so that its locals are unique within the
  declaration like every other.

Terms keep de Bruijn indices. Values identify variables by their locals, which are unique within
a declaration, rather than by de Bruijn levels, so that a value means the same in every scope:
a table keyed by a value's identity is valid wherever the value occurs.

### 10.2 Evaluation

An `Evaluator` belongs to one session: an environment, the configuration, the declaration's
locals, and the session's `Judgements`, the type of a value and definitional equality, which
K-like reduction and structure η need.

```text
evaluate(#i, ρ)              = force(ρ(i))
evaluate(x, ρ)               = the variable of the local x, or its definition for a let (ζ)
evaluate(Sort ℓ, ρ)          = Sort(ℓ[ρ.levels])
evaluate(c.{ℓ⃗}, ρ)           = Applied(Constant(c, ℓ⃗[ρ.levels]), [])           no δ
evaluate(f a, ρ)             = apply(evaluate(f, ρ), delay(a, ρ))
evaluate(fun x : A => b, ρ)  = Lambda(x, delay(A, ρ), Body(ρ, b))
evaluate((x : A) → B, ρ)     = Pi(x, delay(A, ρ), Body(ρ, B))
evaluate(let x := v; b, ρ)   = evaluate(b, ρ :+ Untyped(delay(v, ρ)))              ζ
evaluate(e.i, ρ)             = project(delay(e, ρ), S, i)

apply(Lambda(_, _, Body(ρ, b)), a) = evaluate(b, ρ :+ Untyped(a))                  β
apply(Applied(h, a⃗), a)            = Applied(h, a⃗ :+ a), reduced by ι once its major premise is supplied
project(s, S, i)                   = the field if s is a constructor application of S (a string literal
                                     counts as its constructor form), otherwise Applied(Projection(S, i, s), [])
```

`delay(t, ρ)` is the thunk of `ρ(i)` for `#i`, a ready value for a sort, constant or literal,
and otherwise a delayed thunk, one per occurrence: a term together with the universe instantiation
(if the term has universe parameters) and the entries of the loose bound variables it mentions
(`Occurrence`). Occurrences of a term over the same entries share one thunk whatever environment
and binders surround them, and at whatever de Bruijn indices (terms are compared up to
`LooseRenaming`), as the reference's instantiation leaves a term that does not mention a new
variable untouched.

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
- `unfold(v)` is the δ-unfolding of a constant application whose head unfolds at the levels it is
  given (§5): the constant's value at those levels, applied to the arguments.
- `whnf(v)` repeats `whnfCoreFull`, then the `Nat` extension (§13), then `unfold`.

### 10.4 Readback

`Readback.readback` turns a value into a term. It is syntactic: a thunk is read back from its
origin, its term with the environment substituted, and never forced; a closure likewise, under
its binder. Only the head structure that evaluation computed is new, so the readback of
`whnf(evaluate(t))` has the shape of `whnf(t)` in §8: a reduced head over unreduced,
instantiated arguments. Variables read back as their locals. The term of a value or thunk is
determined by its immutable parts, so each keeps it in a lazy field and a shared part is read back
once; entries of an environment that a term does not mention are not read back.

### 10.5 Sessions on values

A `Session` (`scalean.kernel.typing`) is an evaluator whose judgements are its own: inference on
terms in environments, and the types of values. It serves one declaration, like a `TypeChecker`.

**Inference** follows the rules of §7, on a term and the environment of its bound variables, in
checking or inferring mode, and fails with the same errors. A bound variable has its entry's type:
the declared type of a binder opened by checking, or the value's own type for a binding made by
evaluation. Under a λ, Π or `let`, inference opens consecutive binders with fresh variables at
once. The type of a λ is the Π over the opened variables of the body's type, and the type of a
`let` is the body's type under its `let`s again, unused ones dropped, as the reference's
`mk_pi` builds them: the body's type is read back and closed over the opened locals. A
`let`-bound variable is therefore never free in the type of the whole `let`, and that type
reduces as a closed term.

**The types of values** (`typeOf`) are those of the terms they stand for. A delayed thunk's type
is inferred from its origin, without forcing it; a variable's is its own; an application's is
its head's type instantiated by its arguments; a λ's is found by inferring its body under a fresh
variable. Projections are typed by the rule of §7, on values: earlier fields enter the field
types as projections of the structure, which are not computed unless needed.

**Definitional equality** is conversion on values (§10.6), in standard or eager mode
(`ConversionMode`). The application rule compares the type of an `eagerReduce _ _` argument in
eager mode; every other comparison is in standard mode.

### 10.6 Conversion on values

`ValueConversion` decides definitional equality of two values for a session. It takes the steps
of §9 in the same order, on values. A value is already what step 3 computes, a weak head normal
form with cheap projections. Two steps look at the unreduced terms instead, the quick check on
syntax and `Bool.true` reflection; they see them through the origins of thunks, and comparisons
of arguments, domains and bodies are made on thunks for that reason.

1. **Same terms.** Two thunks or values are equal when they stand for alpha-equivalent terms:
   the terms with their environments substituted, as the reference's instantiation builds them,
   compared by `SyntacticEquality` without building them and without forcing anything. A bound
   variable stands for its entry's term, so a term over an environment, the same term under more
   binders at other indices, and a value built from the same parts are all one term. Structural
   hashes of the instantiated terms (`Thunk.structuralHash`, `Value.structuralHash`, consistent
   with `Expr.structuralHash`) decide most comparisons; equal hashes are confirmed by walking both
   sides, deciding each pair of parts once. This is the reference's quick check on syntax: when
   it misses, the comparison goes on to forcing, proof irrelevance and δ, which can repeat work
   at every level of a term that is equal syntactically.
2. **Quick check** on the forced values: the same terms, or a pair proven equal before; two λs
   or two Πs binder by binder (the domains, then both bodies at one fresh variable whose type is
   the right domain, for as long as both bodies are binders of one kind, then the bodies); two
   sorts by level equivalence; two literals by value.
3. **Reflection.** When the right side's unreduced term is `Bool.true` and the left side has no
   free variables, or in eager mode, the sides are equal if `whnf` of the left is `Bool.true`.
4. **Proof irrelevance**, with the types of values (`typeOfValue`, `isProposition`).
5. **Lazy δ**, a loop over pairs of values: `Nat` offsets; the `Nat` extension, when a side is
   a `Nat` computation and neither has free variables, or in eager mode; one δ step. A δ step
   unfolds by `unfold` (§10.3): the unfolding is glued to its value and computed at most once,
   and nothing is normalized beyond that one step. A projection application against a side that
   unfolds is reduced by `whnfCoreFull` first. Two applications of one definition with a
   regular hint compare their levels and arguments, last to first, before unfolding, unless that
   comparison failed before. Each step ends with the quick check.
6. **Same heads**: the same constant with equivalent levels, the same variable, or projections
   of one field, by lazy δ on their structures and then on the fields as soon as both are
   constructor applications.
7. **`whnfCoreFull`** on both sides; if either changes, the comparison starts over.
8. **Remaining rules**: congruence, whose heads compare as values; η, comparing the λ with
   `fun x => f x`, a closure over the other side `f`; structure η, comparing the constructor's
   fields with projections of the other side, delayed; a string literal against
   `String.ofList`; unit-like types. Otherwise the values are not equal.

**Free variables.** Reflection and the `Nat` extension apply only to terms without free variables
(the reference's `has_fvar`), unless in eager mode. A thunk judges this by its origin, without
forcing it: a delayed term has free variables when it has a free local, or when a loose bound
variable it mentions has an entry with free variables; a `let`-bound variable counts as free, as
the reference's `let` variables do; a ready value, by its parts. The reference asks this of the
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
owned by the session (§17), each side keyed by the term a value stands for (`SyntacticKey`:
equal by `SyntacticEquality`, hashed by the structural hash), as the reference keys them by its
terms. An equality proven once is found again for every value of the same terms, however they
were built.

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

1. jsoniter-scala decodes the line into `ExportLine`, a record with an optional index (`in`,
   `il`, `ie`) and one optional field per record kind, using derived codecs: unexpected fields
   are errors except in the informational metadata and in the payload of `mdata` annotations.
   Enumerated fields decode into wire enums. `hints` is a string or an object; a codec chooses by
   the next token between the derived codecs of the two forms.
2. Validation turns the line into an `ExportRecord`: the metadata, an entry of one table, or a
   declaration, with exactly one payload, the index of the table it defines (if any), indices and
   counts in range, and ASCII decimal numerals. The first record is the metadata, given once, with
   the supported format version.
3. Resolution looks the record's references up in the tables of the lines before it: immutable
   maps from index to name, level and expression, extended by entry records and threaded through
   the fold. Name 0 is the anonymous name and level 0 is `zero`; every other index is defined once
   and before use, in any order. Expressions refer to the tables' values, so resolved terms share
   as the export does.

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
non-canonical quotient constant, or a problem of the declaration stream.

## 16. Command line (`scalean.cli`)

```text
scalean-kernel [--nat-literal-limit BYTES] [--stack-size BYTES] [--jobs N] [--verbose] FILE|-
```

| Verdict | Exit code |
|---|---|
| accepted | 0 |
| rejected: a kernel or replay error, or an invalid export | 1 |
| declined: an unsupported format version or a reached resource bound | 2 |
| error: a violated internal invariant or exhausted memory or stack | 3 |

An invalid command line exits with 64, distinct from every verdict.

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

**Terms.** These are shared by every computation.

| Memoized | Owner and lifetime | Key | Why it is valid |
|---|---|---|---|
| `looseBVarRange`, `looseBVars`, `hasFreeVariables`, `hasLevelParams`, `structuralHash`, `shapeHash` | lazy fields of the node, as long as the node | — | functions of the node's own structure |
| traversal results (§4.6) | one traversal | node and binder depth | a rewrite of a node depends only on the node and the depth |
| alpha-equivalence | one comparison | pair of nodes | equality of two nodes depends only on the nodes |
| equivalence up to loose renaming | one comparison | pair of nodes and binder depth | it depends only on the nodes, the depth and the loose variables of the two roots, fixed for the comparison |

**The syntactic checker** (§7–9). Each table belongs to one `TypeChecker` session.

| Memoized | Key | Why it is valid |
|---|---|---|
| inferred types, per mode | term | inference depends on the session's environment and configuration and on the term; locals carry their types |
| `whnfCore` and `whnf` results | term | likewise; `let`-bound locals carry their values |
| values of definitions, theorems and recursor rules at given levels | constant and levels | an instance depends only on the constant and the levels; sharing it keeps all unfoldings of one instance shared |
| proven equalities | unordered pair of terms | an equality, once established, holds in the session's environment |
| failed argument comparisons in lazy δ | unordered pair of terms | only skips repeating a comparison that failed; the conversion continues as without it |

**Values** (§10). A thunk or value belongs to the session that made it, and only that session's
values reach it.

| Memoized | Owner and lifetime | Key | Why it is valid |
|---|---|---|---|
| forced value | lazy field of the thunk | — | call-by-need: the value is computed once, by the evaluator that made the thunk, from an immutable origin |
| free variables of a thunk | lazy field of the thunk | — | a property of the immutable origin |
| structural hash of a thunk, of a value, of a closure | lazy fields | — | a property of the immutable origin, parts, or environment and term |
| term of a thunk, of a value (readback) | lazy fields | — | a property of the immutable origin or parts; an entry the term does not mention is not read back |
| hashes of instantiated terms within one term | one hash computation | node, environment and binder depth | environments never change their entries; no single object stands for a node in an environment at a depth |
| syntactic comparisons | one comparison | pair of parts, by identity | the parts of thunks and values never change |
| thunks of compound terms | the session | occurrence (`Occurrence`) | evaluation reads only the term, the entries of its loose bound variables and the universe instantiation; entries never change |
| variables and the thunks standing for them | the session | local | locals are unique within the declaration's supply |
| values of constants and recursor rules at given levels | the session | constant and levels (and constructor) | an instance depends only on these and the session's environment |
| `whnf` and δ-unfoldings | the session | value, by identity | both are deterministic functions of an immutable value |
| inferred types, per mode | the session | occurrence | inference reads only the term, the entries of its loose bound variables (values and types), the universe instantiation and the session |
| types of constants at given levels, and types of values | the session | constant and levels; value, by identity | they depend only on these and on the session's environment |
| proven equalities | the session | unordered pair of terms (`SyntacticKey`) | an equality depends only on the terms and the session's environment |
| failed argument comparisons in lazy δ | the session | unordered pair of terms (`SyntacticKey`) | only skips repeating a comparison that failed |

Results that depend on the session (a value's `whnf`, unfolding and type, the variable of a local)
are kept in the session's tables, not in fields of values or locals: they also depend on the
session's environment, which a value does not carry, and a local is seen by every session of its
declaration. A table is dropped with its session. Fields hold only what their object determines
by itself, and a thunk's forced value, which the one evaluator that made the thunk computes.

The quotient package's signatures are built once, with locals of a supply that is not kept; the
shapes of `Eq` and `Eq.refl` it checks are built with a supply of their own check.

Eager reduction (§7) is part of no key. In the syntactic checker it is a flag of the session,
which holds for every comparison made while it is set, also those that reduction makes, as in the
reference. Eager mode does not only find more equalities: literal arithmetic on terms with free
variables answers some comparisons before the comparison of arguments that would prove them, as
in §9 step 5, so the reducts that checker records can depend on the mode in which a term was
first reduced. Sessions on values give the mode to one conversion query only (§10.6); evaluation,
`whnf` and the types of values do not depend on it.

## 18. Deviations from the reference

| Area | Reference (v4.35) | scalean-kernel | Effect |
|---|---|---|---|
| Level order | normal forms compared syntactically | complete decision procedure (§4.4) | accepts more valid declarations |
| Structure η in ι-reduction | no proposition is expanded | proofs of propositions that eliminate into every sort are expanded (§8), as later reference versions do | accepts more valid declarations: `casesOn` built from the recursor computes on opaque proofs |
| Derived constants | constructors and recursors compared | also inductive types and quotient constants | stricter |
| `pow`, `shiftLeft` on literals | refused when the second argument exceeds 32 bits | refused only when the result exceeds the size bound | accepts more |
| Resource bounds | an error, that is a rejection | a decline | the verdict does not claim invalidity |
| `mdata`, `let` non-dependence | kept in terms | dropped when reading | none for checking |
| Eager reduction, on values | the flag holds for every comparison made while the type of an `eagerReduce` argument is compared, including those of K-like reduction | only the comparisons of the query itself (§10.6); reduction compares in standard mode | a K-like reduction inside an eager query does not get eager `Nat` arithmetic; reducts never depend on the mode |
| Conversion on values | the structures of two projections enter lazy δ unreduced; a chain of binders ends at the first body that is no binder syntactically; a body that does not depend on its binder is instantiated with a placeholder | values are weak head normal forms with cheap projections, so structures enter lazy δ reduced, and a chain continues through bodies that reduce to binders; every binder is opened with a variable | the same rules apply, to the reduced terms |
