# One machine: a verified Lean to RAM compiler with its cost calculus

Design study. Goal: no functional cost machine; the extractor and the guest decoder proved efficient directly on the statement's RAM (`Statement/CostMachine.lean`), with asymptotically optimal bounds, pleasant proofs and a cheaper build. Numbers are from `statements-cleanup` and the cold build profile `h5:/root/w/bt-ram/formal/lean_vm/.lake/lake-build.tsv` (instructions, G).

## 0. Recommendation in one paragraph

Keep `Term` as the compiler's intermediate language, but as syntax only: delete its evaluator (`Cost/Machine.lean:135-217`), fuel lemmas (`Cost/Spec.lean`) and `machineCost` (`Cost/Rules.lean:63`). Redefine `Runs` as a Hoare triple on the RAM about `Term`'s generic code (`Ram/Compile.lean:516 compileTerm`), which is exactly today's `SimTerm` (`Ram/Sim.lean:45`) with an additive RAM price instead of `priceFactor a · c` (`Ram/Defs.lean:227`). The per-construct simulation lemmas (`Ram/SimData.lean`, `SimPrim.lean`, `SimCall.lean`) become the core rules; the 170 rules of `Cost/Rules.lean` keep their shape and are restated over named per-construct prices. `cost_compile` keeps its algorithm but emits a Lean price function `f.price` per compiled definition (an exact recurrence, today's `costEq`), so bounds are statements about Lean functions with no `P`, `Includes` or `encodeValue`. Add one RAM-specific structure, the dictionary (memory above the heap read as a map `ℕ → ℕ`, threaded linearly), which gives in-place arrays and direct-address tables at a price of the key's limbs; it removes the `log` and `log²` factors of the sorted maps, sorts and binary searches. Build: the cost layer is 4.9% of the cold build, so this plan cannot make the whole build much faster (about 1% to 2% of CPU); it does remove the serial chain of compiled modules (94 s of wall), which today ends 22 s before the critical path.

## 1. What exists

**Layer 1, functional.** `cost_compile` (`Cost/Compiler.lean`, 1,950 lines) walks a Lean definition's body (`translate`, line 624), applies rules by unification on the encoded value (`rules`, line 44; `tryRule`, line 1474) and emits per function: `costBody` (a `Term`), `costIdx`, `costDeps`, `costRun`, `costSpec` (`RunsBody P idx args (encodeValue (f x)) (machineCost P idx args)`), `costEq` (the price recurrence, folded by `Cost/Fold.lean`) and branch equations (`compileFn`, lines 1553-1810). 471 `cost_compile` commands in 34 modules. `Runs` is `∃ fuel, evaluateTerm … = some (v, c)` (`Cost/Spec.lean:77`). Primitive prices mirror the RAM's limbs (`Cost/Machine.lean:77 PrimitiveOperation.apply`) but arrays are persistent: `arraySet` and `arrayPush` cost the array's size.

**Bounds.** 19.3k lines (`Cost/Bounds/` 5.7k, `Bounds/Guest/` 6.1k, `Bounds/Decoder/` 2.2k, `AS/Bounds/` 4.9k, `Bounds/Sizes/` 0.3k). Shape: `rw [X.costEq P hP]`, limb facts, `omega`. 626 mentions of `machineCost`, 1,015 of `costEq`, 1,860 `by includes` (sublist proofs of `Includes P deps`). Files with no machine mention at all: 1.6k lines (`Bounds/Layout`, `Guest/Valid`, `Guest/Basic`, `Sizes/Transcript`, `AS/Bounds/{Facts,Budget,Roots}`, `Decoder/{PreTableShape,PreTestDefs,ReplayLength,GuestTablesBounds}`).

**Layer 2, RAM.** `Ram/Compile.lean` compiles any `MachineProgram` (frames on a write-once heap, records for constructors, arrays and closures, a trampoline for `case`); `Ram/Simulate.lean:40 simulate_all` proves every functional run simulated at `priceFactor a = 20a + 16` (`a = 3`: 76) per functional unit, by one induction over per-construct lemmas; `Ram/Bridge.lean:710 outputWithin_compile` adds the prelude and epilogue. The budgets then keep a `2^7` slack for the factor and the flat parse (`Cost/Prices.lean` header, `AS/Within.lean asBudget_le_statement`). `Cost/Flat/` (4.4k lines) parses the flat `List ℕ` input into values and flattens the output, compiled and priced like the rest.

**Asymptotics today.** Extractor budget `2^65 + 2^(2μ+16) + (N + 2^30)·L²·(2^22 + 256L)` (`Statement/CostMachine.lean:213`): the `L²` is the Bentley-Saxe sorted maps (`Bounds/SortedMap.lean`, a binary search per level). Decoder budget `(steps + 2^κ + 2^22)·(2^31 + 2^22·log₂ steps)` (`Statement/LeanVmGuest.lean:418`): the `log` is a stable sort of the states and binary searches for frames; the address table is `(74κ + 121)·2^κ` (a merge sort of `g^i`, `Bounds/Runner.lean powTable_cost`); every memory read is a binary search (`Bounds/Step.lean memRead_cost`, `111 + 36·log₂|memT|`). One step costs `≈ 2^18.6`, mostly Keccak-f at `335,259` (persistent `Vector.setIfInBounds`, 26 per write).

## 2. Architecture: one semantics, the RAM's

### 2.1 Why keep `Term`

Three options were weighed.

1. **Emit RAM instructions per function and prove a Hoare triple per function.** Rejected: every compiled function's proof would reason about instruction lists (`CodeAt`, pc arithmetic, register disjointness) in the kernel, hundreds of times; the generic code generator and its once-proved lemmas are what make today's layer 2 cheap.
2. **Reflection** (a reflected source language with a checked evaluator). Rejected: the sources are ordinary Lean definitions shared with the functional correctness proofs; translation validation by rule derivations is the natural fit, and its kernel cost is moderate (compiled modules: 954 G for 471 functions, about 2 G each).
3. **`Term` as syntax, the RAM as its only semantics.** Chosen. The code generator (`compileTerm`), the memory map (`Layout`), the value representation (`ValRep`) and the per-construct lemmas exist and are proved once. What changes is the judgment the compiler targets and the price it carries.

### 2.2 Values in memory: reuse `Ram/Defs.lean` unchanged

`MachineValue` stays as the logical value type (moved from `Cost/Machine.lean` to `Ram/Value.lean` with `Term`, `PrimitiveOperation` minus its `apply`, and the `MachineEncoding` instances, lines 1-130 and 277-448). Representation as today: `ValRep L D m w v` (`Ram/Defs.lean:130`), frozen cells `D`, write-once heap, `Extends` (line 148), frames (`FrameInv`, `CallFrame`), operands and destinations. New: the dictionary region (section 4) and a fixed address bound.

```lean
namespace LeanVM.Ram
/-- Heap accesses are priced at `A` limbs: the heap stays below `heapCap`. -/
def A : ℕ := 3
def heapCap : ℕ := 2 ^ (64 * A)
```

Today `a = limbs Hmax` is a parameter fixed at `3` at the end (`Cost/KnowledgeExtractor.lean:211 flatExtractor_limbs_le`, addresses below `2^192`). Fixing it in the judgment makes every price a numeral expression again, so `omega` keeps working. The end theorems discharge `heap + maxFrame · price < 2^192` once (budgets are below `2^170` for `N ≤ 2^128` and `steps < 2^128`). If that margin feels thin, `A = 4` costs one limb more per heap access.

### 2.3 The judgment

New file `Ram/Runs.lean`, replacing `Cost/Spec.lean` and `Ram/Sim.lean`:

```lean
/-- The dictionary's model: the memory above the heap, `0` where never written (section 4). -/
structure Dict where get : ℕ → ℕ

/-- **A run on the RAM**: from any state where the invariants hold, the environment `env` is in
the frame and the dictionary holds `d`, `t`'s code ends past itself with `v` in its destination,
the dictionary holding `d'`, at price at most `c`. -/
def RunsS (P : MachineProgram) (env : List MachineValue) (d : Dict) (t : Term) (v : MachineValue)
    (d' : Dict) (c : ℕ) : Prop :=
  RamSupported P = true → InProgram P t →
    ∀ ⦃ops next pc dest s D f fp⦄, let L := layoutOf P; let r := compileTerm L ops next pc dest t
      CodeAt (compile P) pc r.1 → s.pc = pc → r.2 ≤ L.frameSize f → Inv L D s heapCap →
      FrameInv L D s f fp next → EnvOK L D s.m fp ops env → DictOK s.m d → … →
      s.m rHP + (L.maxFrame + 2) * c ≤ heapCap →
      ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv L D' s' heapCap ∧
        FrameInv L D' s' f fp r.2 ∧ Extends D D' s.m s'.m ∧ Footprint D D' fp next r.2 dest (s.m rHP) ∧
        DestHolds L D' s'.m fp dest v ∧ DictOK s'.m d' ∧ s'.cost ≤ s.cost + c ∧ s'.input = s.input ∧
        s'.output = s.output

/-- A run that leaves the dictionary alone, whatever it holds: what almost every rule states. -/
def Runs P env t v c : Prop := ∀ d, RunsS P env d t v d c
def RunsList …   -- `SimList` likewise
def RunsBodyS (P) (f : ℕ) (d : Dict) (vs : List MachineValue) (v) (d' : Dict) (c : ℕ) : Prop  -- `SimBody` likewise
def RunsBody P f vs v c : Prop := ∀ d, RunsBodyS P f d vs v d c
def RunsApp P (g : MachineValue) (vs) (w) (c) : Prop  -- a closure applied, as today but priced
```

The leaf clause of `SimTerm` (an operand, no code) is kept as a separate conjunct as today. The consumer's reserve (`reserve a`, `Ram/Defs.lean:230`) disappears: a node pays its own operand fetches in its own price (a fetch is `2A` for a slot, `1` for a constant; prices take the slot's), so leaves cost `0` and prices are plain sums.

### 2.4 Core rules: today's sim lemmas, repriced

| rule (new `Ram/Rules/Core*.lean`) | from | own price (named in `Ram/Price.lean`) |
| --- | --- | --- |
| `Runs.var`, `Runs.val` | `sim_position`, `sim_literal`, `sim_leaf` (`SimData.lean:271-320`) | `0` (the consumer fetches) |
| `Runs.op` | `sim_primitive` (`SimPrim.lean:267`), `SimPrim/Scalar.lean` | `Price.op o a b`: `Machine.Op.price` plus fetches and the put |
| array `size`, `get`, `ofList`, `toList`, `replicate` | `SimPrim/Arrays.lean` | `Price.arrGet`, … (`n` copies priced per entry) |
| `Runs.ctor`, `Runs.field`, `Runs.closure` | `sim_constructor`, `sim_field`, `sim_closure` (`SimData.lean:418, 693, 775`) | `Price.ctor n`, `Price.field`, `Price.closure n` |
| `RunsS.case`, `RunsS.letIn` | `sim_case`, `sim_letIn` (`SimData.lean:1026, 375`) | `Price.case alts fields`, `Price.letIn` |
| `RunsS.call`, `RunsS.applyClosure`, `RunsBodyS.intro` | `sim_call`, `sim_applyClosure`, `sim_body` (`SimCall.lean:402, 721, 214`) | `Price.call n`, `Price.apply n m` |
| `RunsBodyS.induction` | `Cost/Rules.lean:89` | none: strong induction on a measure, no fuel |
| `Dict.get`, `Dict.set` rules | new | `Price.dictGet k`, `Price.dictSet k` |

Each lemma's proof is the corresponding sim proof with the price conclusion `s'.cost + reserve a ≤ s.cost + priceFactor a * c` replaced by `s'.cost ≤ s.cost + Σ children + Price.x`; the stepping, footprint and representation arguments are unchanged. The array mutators `arraySet`, `arrayPush`, `arrayAppend`, `arrayExtract` are dropped from the primitive set (their copy loops are most of `SimPrim/Arrays`, 619 G, the costliest cost-layer module): sources use the dictionary for in-place updates, and `Array.push`/`++` in a fold become a list then `ofList`.

Then `Cost/Rules.lean`'s 170 rules restate mechanically: same hypotheses and terms, prices from `Price`. Example:

```lean
theorem Rule.cons (h : Runs P env t (encodeValue a) c) (hl : Runs P env u (encodeValue l) d) :
    Runs P env (.constructor 1 [t, u]) (encodeValue (a :: l)) (c + d + Price.ctor 2)
theorem Rule.caseList (h : RunsS P env d₀ t (encodeValue l) d₁ c) (h₀ : l = [] → RunsS P env d₁ a (encodeValue e₀) d₂ c₀)
    (h₁ : ∀ x xs, l = x :: xs → RunsS P (encodeValue x :: encodeValue xs :: env) d₁ b (encodeValue (e₁ x xs)) d₂ (c₁ x xs)) :
    RunsS P env d₀ (.case t [a, b] [0, 2]) (encodeValue (List.casesOn l e₀ e₁)) d₂
      (c + List.casesOn l c₀ (fun x xs ↦ c₁ x xs + Price.fields 2) + Price.case 2)
```

Only the binding forms (`letIn`, `case*`, `ite`, `call`) need `RunsS` versions; the primitives keep `Runs` and lift by `Runs.toS`.

### 2.5 The end theorem

`Ram/Bridge.lean` keeps the prelude (input into an array) and the epilogue (the output list written out) and replaces `simulate_all` by the entry's run:

```lean
theorem outputWithin_of_runsBody (hP : RamSupported P = true) (h : RunsBody P 0 [x] v c)
    (hv : v = outputList out) (hs : ramSize P ≤ s) (hn : … ≤ heapCap)
    (hb : c + Price.prelude P n + Price.epilogue o ≤ budget) :
    Machine.outputWithin (compile P) s budget l = some out
```

`ramPrice` (`Ram/Compile.lean:685`) and its `priceFactor` go; the budgets lose their `2^7` slack.

## 3. The cost calculus

### 3.1 A price function per definition

`cost_compile f := F` already computes the price `c` as a Lean expression in the parameters (it is the last component of `translate`). Instead of `machineCost` (`Classical.choose`, `Cost/Rules.lean:63`), emit it as a definition:

```lean
-- non-recursive: the folded price
def f.price (x₁ … xₙ) : ℕ := C
-- recursive with `measure m`: the same recursion, the recursive call's price guarded by the proof
-- `m y < m x` that `translateSelfCall` already builds for the induction hypothesis
noncomputable def f.price : T → ℕ :=
  (invImage m Nat.lt_wfRel).wf.fix fun x pr ↦ C[pr y h]
theorem f.price_eq (x) : f.price x = C[f.price y]            -- `WellFounded.fix_eq`; today's `costEq`
theorem f.price_nil … / f.price_succ …                         -- today's branch equations
theorem f.costSpec (P) (hP : Includes P f.costDeps) (x) :
    RunsBody P f.costIdx [encodeValue x…] (encodeValue (F x…)) (f.price x…)
```

* A function parameter `g` gets a price parameter `pg : α → β → ℕ`; the spec takes `∀ a b, RunsApp P gv [encodeValue a, encodeValue b] (encodeValue (g a b)) (pg a b)` (replacing `appCost`, `Cost/Rules.lean:104`). Library prices are then generic: `List.foldl.price pg init l`, `mergeSort.price plt l`.
* A dictionary parameter makes the price depend on it (`f.price d x`) and the spec a `RunsBodyS` with `d' = (F d x).1`.
* Callee prices appear as `g.price args`, never as `machineCost P g.costIdx [encodeValue …]`.

Bounds become statements about Lean functions:

```lean
-- today (`Bounds/Runner.lean`)
theorem powPairs_cost (hP : Includes P powPairs.c114.costDeps) : ∀ n i x, n + i < 2 ^ 64 →
    machineCost P powPairs.c114.costIdx [encodeValue n, encodeValue i, encodeValue x] ≤ 52 * n + 5
-- new
theorem powPairs_price : ∀ n i x, n + i < 2 ^ 64 → powPairs.c114.price n i x ≤ K * n + K₀
```

No `P`, no `hP`, no `by includes` (1,860 today), no `encodeValue` lists, no `appCost` unfolding. A price is a total function, so a lemma can be tested by `#eval` on the computable non-recursive ones, and a bound file never imports the compiler's machinery beyond `price_eq`.

**Prices are exact recurrences of an upper bound.** The RAM's price of a run depends on addresses (heap pointers), which the Lean value does not fix; each construct's `Price.x` is the bound at `A` limbs and the slot fetch, so `f.price` is exact as a definition and an upper bound of every run. This is what makes `price_eq` an equation and `omega` the closing tactic, as today.

### 3.2 Porting the 19k lines

| part | lines | treatment |
| --- | --- | --- |
| machine-free algebra (files above, limb lemmas of `Bounds/Basic`, the potential method of `Bounds/SortedMap`, `log` lemmas) | about 2.5k | kept verbatim |
| recurrence glue for code that stays (Keccak, field ops, WHIR, Newton, descent, readers, signatures, DA, kids, flat parse) | about 11k | mechanical rewrite, then constants |
| sorted maps, merge sorts, binary searches, entry and pc tables, address table (`SortedMap`, `Transcript`, `TranscriptReplay`, `Leaves`, `ListLib` sorts, `Guest/Search`, `Decoder/{EntryMaps,EntryArray,PcTable}`, `Runner` tables, much of `AS/Bounds/Replay`) | about 5k to 6k | replaced by dictionary versions (section 4), not ported |

The mechanical rewrite is a script: `machineCost P X.costIdx [encodeValue a, …]` to `X.price a …`, `X.costEq P (hP|by includes)` to `X.price_eq`, drop `(hP : Includes …)` binders and `(by includes)` arguments, `appCost P (.closure X.costIdx us) vs` to `X.price us… vs…`, `RunsApp.of_spec (X.costSpec P _ …)` arguments to nothing (prices are passed, not runs). The constants then change: each per-construct price is a few `A` against today's `1` to `3`, so every stated numeral moves. Proofs end in `omega`, whose counterexample names the needed constant; put each file's constants as `abbrev`s at its top so a change is one line, and let the composite bounds (`asPrice_le`, `decoderPrice_le_exact`) be sums of named per-part prices, never re-expanded numerals.

## 4. RAM-specific data structures: the dictionary

### 4.1 Model and representation

The RAM's memory is `ℕ → ℕ`, zero-initialized, priced at the address's limbs. Above the heap it is already a dictionary keyed by numbers. Expose exactly that:

```lean
structure Dict where get : ℕ → ℕ                       -- the model: `0` where never written
def Dict.set (d : Dict) (k v : ℕ) : Dict := ⟨Function.update d.get k v⟩
def dictAddr (k : ℕ) : ℕ := (k + 1) <<< (64 * A)        -- above `heapCap`, injective
def DictOK (m : ℕ → ℕ) (d : Dict) : Prop := ∀ k, m (dictAddr k) = d.get k
```

`get` is a shift, a load and nothing else; `set` a shift and a store. Price `Price.dictGet k = limbs k + A + 1` (the shift) `+ limbs k + A + 1` (the load) `+` the fetches, so `O(limbs k)`. Values are numbers (a position, an index, a count); a structured value lives in a persistent array and the dictionary maps to its index. Disjointness from the heap and the frames is `dictAddr k ≥ heapCap > every frozen cell`, so a dictionary write is a write outside `D`, and `Extends` (`Ram/Defs.lean:148`), hence every `ValRep`, survives it with the existing lemmas (`Ram/Repr.lean ValRep.mono`). The prelude never writes there, so the entry starts with `DictOK m ⟨fun _ ↦ 0⟩` for free.

**Namespaces, not allocation.** Several tables are one dictionary with keys `k <<< 8 ||| tag` (a static tag) or `k <<< 64 ||| epoch` (an epoch counter the Lean code threads, for a table rebuilt per candidate stack). No allocator, no clearing, no new invariant.

**In-place arrays** are the same thing: entry `i` of array `tag` at key `i <<< 8 ||| tag`, read and written at `O(A)` for word-sized indices. Keccak-f on 25 lanes in place costs a few RAM steps per lane operation instead of today's 26 per `setIfInBounds`.

### 4.2 Linearity, checked by the kernel for free

Sources thread one `Dict` linearly: a function takes `d : Dict` and returns `Dict × α`, or is written in `StateM Dict` (the compiler unfolds `StateT.bind`, `get`, `set`, `modifyGet` to the same thing). The compiler tracks which free variable is the current dictionary; a `Dict`-typed variable that is not current has no rule that applies (the judgment's input store is `d`, and only `x = d` closes a `Dict.get x k` premise), so a stale use fails to compile instead of being unsound. No affine type system is trusted; the derivation is the check. Restriction: a `Dict` is never stored in a constructor, captured by a closure, or passed as one of two dictionaries.

### 4.3 What it buys

| part | today | with the dictionary |
| --- | --- | --- |
| transcript index, first answers, preimage index (`Protocol/Extraction/Fast/{SortedMap,Lookup,Transcript}.lean`) | `O(N·log² N·25)` | `O(N·(25 + A))`: key = the 1600-bit state, 25 limbs |
| decoder address table, `g^i` to `i` (`Guest/Fast/DiscreteLog.lean`) | `(74κ + 121)·2^κ` | `O(2^κ)`, key = the 64-bit lane |
| memory read in a candidate run (`Bounds/Step.lean memRead_cost`) | `111 + 36·log₂|memT|` | `O(A)` |
| decoder's states filed per function entry (stable sort) and frame lookups (`Guest/Fast/Search.lean`) | `O(steps·log steps)` | `O(steps)`: buckets keyed by entry pc |

So the decoder becomes `O(steps + 2^κ + 2^ℓ)`, linear in what it must read and replay, which is optimal. The extractor's transcript part becomes `O(N·(25 + A))` instead of `O(N·L²·25)`, and its candidate runs lose the `log` of each memory read; its `2^(2μ)` term is the agreement-set descent's level 0 (`AS/Within.lean` header), an algorithmic choice the compiler cannot change. Keccak-f's constant (`2^18.35` today per `KECCAK` step) drops by an estimated order of magnitude with in-place lanes; that is a constant, not an exponent.

### 4.4 Proving uses

Functional correctness of the rewritten sources is about `Function.update` (`get` after `set` is `simp`), simpler than today's sorted-map invariants (`Protocol/Extraction/Fast/SortedMap.lean`). Key encodings need an injectivity lemma per key type (a Keccak state's lanes packed into one number: `Σ lane_i·2^(64i)`, injective on `UInt64` lanes). Prices are sums of `Price.dictGet (key x)`, bounded by `25 + A + O(1)` per state key.

## 5. Build speed

**Measured** (cold build, `lake-build.tsv`): total 90,372 G. `LeanVM.Guest` 72,504 G (80%). The cost layer: `LeanVM.Cost` 2,584 G (126 modules), `LeanVM.Ram` 1,655 G (20 modules), cost tests 186 G: about 4,400 G, 4.9%. Within it: bounds 1,339 G, compiled modules 954 G, compiler and rules 126 G, RAM simulation 1,170 G (`SimPrim.Arrays` 619, `SimCall` 172), program sizes 476 G (`Ram.DecoderSize` 262, `Ram.ExtractorSize` 159, `Ram.Size` 54), `Bridge` 73.

**Wall.** Critical path 292 s, all in `LeanVM.Guest` (128 cores). The compiled modules form one serial import chain because `nextIndex` (`Cost/Compiler.lean:243`) numbers functions from everything imported (`Extractor/Transcript.lean:16` says so): `Decoder.Log` (179 s) to `KnowledgeExtractor` (270 s), 94 s serial, 22 s off the critical path. If the guest gets faster, this chain is next.

**What the new design changes.**

* Deleted: the evaluator and fuel lemmas, `simulate_all`, `machineCost`, `appCost`, the array mutators' simulation (most of the 619 G), `priceFactor` bookkeeping. Moved, not deleted: the per-construct RAM lemmas (they are the rules).
* Bounds lose every `Includes` proof and `encodeValue` term; the sorted-map and sort bounds (the costlier ones: `Bounds.Transcript` 122 G, `Decoder.EntryArray` 79 G, `AS.Bounds.Replay` 166 G in part) are replaced by shorter dictionary bounds.
* Function indices from a stable hash of the function's name into blocks (as `Guest/Pack`'s `packOf`, `notes/per-function-cone.md`), densified by the linker (`MachineProgram.ofList` over the present indices, `layoutOf`'s `entry` a lookup): a compiled module imports only its callees, so the 34 compiled modules build in parallel.
* Program size per function: each body's `sizeTerm` (`Ram/Size.lean`) proved by `decide +kernel` in its own module, summed at the link, instead of one evaluation of the whole program (`Ram/ExtractorSize.lean`, `DecoderSize.lean`): same total, parallel and incremental.

**Honest projection.** CPU: from about 4,400 G to about 3,000 G to 3,500 G, so 1% to 2% of the cold build. Wall: the compiled chain no longer exists; the end theorems finish within a few modules of their last compiled dependency. A build several times faster needs work on `LeanVM.Guest` (`notes/kernel-cost.md`, `notes/per-function-cone.md`), outside this plan.

## 6. Migration

### 6.1 Delete, keep, rewrite

* **Delete:** `Cost/Machine.lean` evaluator and `outputWithin` (lines 135-275), `Cost/Spec.lean` (fuel, `Runs` by evaluation), `machineCost`, `RunsBody.withMachineCost`, `appCost` (`Cost/Rules.lean:56-120`), `Ram/Simulate.lean`, `Ram/Sim.lean` (its definitions become `Ram/Runs.lean`), `priceFactor`, `reserve`, `ramPrice`, `heapBound`, the array mutators' code (`primBodyI` arms, `Ram/Compile.lean:399-442`) and proofs, `LeanVMTests/Cost/Machine*`.
* **Keep:** `Statement/CostMachine.lean` (the trusted RAM; only its budget and size constants may change, last), `Ram/Defs.lean`, `Ram/Steps.lean`, `Ram/Repr.lean`, `Ram/Compile.lean` (code generator, minus mutators, plus dictionary ops), `Ram/Size.lean`, `Ram/InputBound.lean`, `Ram/Side.lean`, the encodings, `Cost/Fold.lean`, the compiled sources' modules (their `cost_compile` lines), machine-free bounds.
* **Rewrite:** `Cost/Rules.lean` (restated, same proofs modulo price), `Cost/Compiler.lean` (price definitions, store threading, index blocks), `Ram/Sim*.lean` into `Ram/Rules/Core*.lean`, `Ram/Bridge.lean` (the entry's run instead of the simulation), the bounds (script plus constants), `Cost/KnowledgeExtractor.lean` and `Guest/DecoderProgram.lean`, the sorted-map, sort and search sources and their bounds (dictionary).

### 6.2 Task DAG

Phase 1 gives one machine with today's algorithms; phase 2 gives the asymptotics. The statement stays fixed until T12: every new price is proved within today's budgets (new ≤ old), so nothing trusted moves during the migration.

| task | inputs | outputs and statements | after |
| --- | --- | --- | --- |
| **T0 interfaces** | this note | `Ram/Runs.lean` (`Dict`, `DictOK`, `RunsS`, `Runs`, `RunsList`, `RunsBodyS`, `RunsBody`, `RunsApp`), `Ram/Price.lean` (named prices), the core rules' statements with `sorry`, the new `outputWithin_of_runsBody` statement with `sorry` | none |
| T1a scalars | `SimPrim.lean`, `SimPrim/Scalar.lean` | `Runs.op` for every scalar primitive | T0 |
| T1b data | `SimData.lean` | `Runs.var/val/ctor/field/closure`, `RunsS.case/letIn` | T0 |
| T1c calls | `SimCall.lean` | `RunsS.call`, `RunsS.applyClosure`, `RunsBodyS.intro`, `RunsBodyS.induction` | T0 |
| T1d arrays | `SimPrim/Arrays.lean` | `size/get/ofList/toList/replicate` rules; mutators removed from `PrimitiveOperation`, `compileTerm` | T0 |
| T2 dictionary | `Ram/Compile.lean`, `Ram/Repr.lean` | `dictGet`/`dictSet` primitives, code, `DictOK` preservation, their rules and `Price`s, size accounting | T0 |
| T3 bridge | `Ram/Bridge.lean` | `outputWithin_of_runsBody` proved; `DictOK` at entry | T1c |
| T4a-d rules | `Cost/Rules.lean` by section (data and matches; `ℕ`; words, `K`, `E`, `UInt8`; arrays, vectors, decide) | the 170 rules over the new judgment, proofs from core statements | T0 (proofs close when T1 lands) |
| T5a price defs | `Cost/Compiler.lean` | `f.price`, `price_eq`, branch equations, spec at `f.price`, price parameters for function arguments; `Cost/Fold.lean` folds `Price` names | T0, T4 statements |
| T5b store threading | same | `Dict` parameter kind, `RunsS` premises, `StateM Dict` unfolding, the "current dictionary" check | T5a, T2 |
| T5c index blocks | same, `Ram/Size.lean` | name-hashed index blocks, linker densification, per-function size theorems; the compiled modules' import chain cut | T5a |
| T6 recompile | the 34 `cost_compile` modules | all 471 functions compile; fixes where a source used an array mutator (rewrite to list then `ofList`, or dictionary) | T5a (T5c for parallel builds) |
| T7a-j port bounds | bounds by directory, about 10 agents (`Bounds/` core; `Bounds/Guest` in 3; `Bounds/Decoder`; `AS/Bounds` in 3; Flat prices; FieldLib, Step) | the kept bounds at `f.price`, constants as `abbrev`s; the replaced files left out | T6 for the functions each file prices |
| T8 end theorems | `Cost/KnowledgeExtractor.lean`, `Guest/DecoderProgram.lean`, `Cost/Prices.lean`, `AS/Within.lean` | `extractorComputedBy_eq` and the decoder's theorem through `outputWithin_of_runsBody`, within today's budgets, no `2^7` slack | T3, T7, T10, T11 |
| T9 delete | section 6.1 | old layer gone, `lake build` and `formal/check-all.sh` green | T8 |
| **T10 extractor tables** (phase 2) | `Protocol/Extraction/Fast/{SortedMap,Lookup,Transcript,Replay}.lean` | dictionary sources, their functional correctness, their compiled bounds `O(N·(25 + A))` | T5b |
| **T11 decoder tables** (phase 2) | `Guest/Fast/{DiscreteLog,Search,PreTable}.lean`, `Protocol/Extraction/Fast/{DiscreteLog,Address,RunVec}.lean` | dictionary address table, memory reads, frame lookups and state filing; bounds `O(steps + 2^κ + 2^ℓ)`; in-place Keccak lanes | T5b |
| T12 statement (user's decision) | `Statement/CostMachine.lean:213, 238`, `Statement/LeanVmGuest.lean:404, 418`, `statement.tex` | tight budgets (decoder linear, extractor without `L²`) and the new size bounds | T8 |

Parallelism: after T0, T1a-d, T2, T4a-d and T5a run at once (9 agents); after T5a and T6, T7a-j, T10 and T11 (12 agents). Critical path: T0, T1c, T5a, T5b, T10 or T11, T8. If phase 2 is deferred, T8 can instead use ported sorted-map bounds (about 5k lines ported then later deleted); the DAG above avoids that double work at the price of a longer critical path.

### 6.3 Risks

1. **Compiler surgery** (T5a, T5b) is the riskiest engineering: `compileFn` is 260 lines of term construction; generating `WellFounded.fix` with the guarded recursive prices and proving `price_eq` by `fix_eq` is new. Mitigation: T5a alone first, on `LeanVMTests/Cost/Samples`; T5b only after.
2. **Repricing the sim lemmas** (T1): the stepping proofs stay, but every price conclusion changes from a factor to a sum; `SimData.lean` (1,181 lines) and `SimCall.lean` (1,034) carry most. Medium effort, low conceptual risk.
3. **Constant churn** in 11k lines of bounds: mechanical, parallel, tedious; tight composite bounds may need restating as sums of named parts.
4. **Address margin:** `A = 3` needs every run's heap below `2^192`; true at the deployed shapes, proved once per end theorem. Choose `A = 4` if the margin is in doubt.
5. **Phase 2 touches functional correctness** of the fast extractor (2.2k lines) and decoder (3.9k lines). Their proofs about sorted maps are replaced by `Function.update` reasoning, simpler, but the restructuring to thread a `Dict` is real work.
6. **Program size bounds are trusted constants** (`299277`, `787241`): `program.size ≤ bound` tolerates a smaller program; a larger one (dictionary code, longer price-free code paths) needs T12 earlier.
7. **Build:** the gain is real but small (section 5); do not sell this plan on build time.
8. **Not addressed:** the `2^(2μ)` descent term and the per-instruction Keccak cost are algorithmic.

## 7. Decisions for the user

1. `A = 3` or `A = 4`.
2. Phase 2 inside the critical path (no double porting) or after a phase 1 that ports the sorted-map bounds.
3. Sources with a `Dict` written as explicit `Dict × α` threading or in `StateM Dict`.
4. When to tighten the statement's budgets and size bounds (T12).
