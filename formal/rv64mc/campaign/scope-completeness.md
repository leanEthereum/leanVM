> **Decision (user, 2026-11-30): option (a).** `CompleteVerdict` quantifies over compiled programs: `decodeInput words = some (bytecodeWords program, publicInput, proof)` and `verify (bytecodeWords program) publicInput proof = true` imply a halt with `0` (Section 1). It is added beside `SafeVerdict`/`BoolVerdict` in `EndStatement.lean`, no existing definition changes, and the proof work starts only after `rv64_safeVerdict_w` and `rv64_boolVerdict_w` are closed.

# Scoping completeness (`CompleteVerdict`, `v = 0 ↔ verify`) for rv64mc

Branch `formal/rv64mc-safety` at `0a06d5e53`. Read-only: no file in the repository edited, no build run. Paths are relative to `formal/rv64mc/` (`Rv64mc/…` is the Lean tree).

## 0. Summary

* **The sketched target is false as stated.** The guest answers `REJECT` when `Bytecode::new` fails (`guest/src/main.rs:128-130`), i.e. when `is_valid_encoding_of_a_leanisa_program` fails (`crates/verifier/src/bytecode.rs:143-162`; Model `validEncodingRust`, `Rv64mc/Model/Bytecode.lean:63-66`, `newRust` :139-142). That check (a one-hot opcode in slot 3, slots 0-2 zero, the deref and keccak flags, zero padding) is **not part of the statement's verifier**. `leanVmVerifierProgram` (`formal/Statement/LeanVmVerifier.lean:2183`) checks only the lengths, through `buildLayout` (:1147-1160, power of two, `logLength - busBits ≤ 30`). So `verify bc pi pf = true` with `bc` badly encoded is not excluded by anything provable, and on such an input the binary answers `1`. Two fixes, which only the user can choose between because each changes the trusted statement:
  - (a) **Restrict the hypothesis to compiled programs** (recommended): `decodeInput words = some (bytecodeWords program, pi, pf)`, where `bytecodeWords` is already in the statement (`formal/Statement/LeanIsa.lean:469`). This needs one new Model lemma, `validEncodingRust ((bytecodeWords program).map toBitVec) = true`. I checked it by reading: `busCode = g^k` gives the one-hot opcode, `derefFlags` gives (0,0),(1,0),(0,1), and `keccakOutputFlags` gives (0,0),(1,0),(1,1) (`LeanIsa.lean:41-47, 422-466`).
  - (b) **Transcribe `ValidEncoding`** into `EndStatement.lean` (about 20 trusted lines) and state the exact characterisation `v = 0 ↔ decodes ∧ ValidEncoding bc ∧ verify`.
* **Route: combination.** Combine `MainSpecB` (total: on decodable input, `v ∈ {0,1}`) with a new partial windowed contract `MainSpecCW` (`a0 ≠ 0 →` the Model verdict is false) through the existing `HoldsT.of_holds` (`Core/HoldsTOfHolds.lean:44`). Then add a post-generic copy of `halts_of_main_with` and a Model **completeness** theorem: the statement accepts ⇒ `mainVerdictRust = true`. No new total contract is needed.
* **The binary side is nearly ready.** Every `Result`-returning contract on the path from `walk` down already states the Model's result on both branches. The exceptions are `walk`/`verify_execution` (`Spec/Walk/Execution.lean:30-32`, `ResultOkAt → isSome`) and `main` (`MainPost`, by design). `walk` is still class C with no proof, so switching its target now costs little.
* **The Model side is the main cost.** `walkRust_sound` (`Model/Walk.lean:655`) is soundness only. The converse simulation `Comp` exists (`Model/Transcript.lean:1369-1559`) but covers only the transcript primitives, the bus, the table sumcheck, three WHIR pieces and Keccak's `verify_layer`. It is missing for the layout, the Keccak phase, the ring switch, the stacked WHIR opening with Merkle, the walk's assembly and the top-level `runProof` converse.
* **Cost:** about 3-5.5k new lines, 8-11 batches beyond `MainSpec` and `MainSpecB`, provided `walk` and `main` are proved two-sided from the start.

## 1. Route

### 1.1 What `HaltsSafely` and `MainSpecB` already give

`rv64_halts_with` (`Final/EndT.lean:70-85`) turns a total `main` contract with stopping set `Stop` into `∃ n v, Halts s n v ∧ V words v`. With `MainSpecB` (`Final/MainSpecB.lean:35-37`), `v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none)` (`Final/HeadlineW.lean:49-55`). So on a decodable input the run halts with `v ∈ {0,1}`, and `Halts.unique` (`Final/HaltsSafely.lean:56`) makes it the only run. Completeness therefore reduces to **`v = 1 → ¬(ValidBytecode ∧ verify)`** on decodable inputs, which is a partial statement.

### 1.2 The three options

| option | what it needs | verdict |
| --- | --- | --- |
| **A. Combination**: `MainSpecB` plus a partial windowed `MainSpecCW` whose post is `a0 ≠ 0 → ∀ bc pi pf, decodeInput words = some (bc,pi,pf) → mainVerdictRust (bc.map toBitVec) (digestBits pi) pf = false` | `HoldsT.of_holds` (`Core/HoldsTOfHolds.lean:44-52`) gives `HoldsT … (MainPre ∧ MainPre ∧ Windows) (MainPostT ∧ PostC) (Stop := MainStopB)`. Absorbing the `Windows` conjunct takes a small lemma (`HoldsT`'s precondition already carries `Windows`, `Core/HoldsT.lean:20-26`). Then a copy of `Start.totalWith`/`halts_of_main_with` generic in the post (`Final/StartT.lean:47-55, 107-123` fix `Post := MainPostT`; generalise `h0 h1` to `hPV : Post → V (r' .x10)`). | **Cheapest.** No new total proofs. The partial `MainSpecCW` can share `MainSpec`'s proof of `main` (`Proof/Walk/Main{Base,Entry,Stream}.lean`). |
| B. A stronger partial post only (`a0 = 0 ↔ …`) | Still needs `MainSpecB` for termination and `v ≠ 2`. A partial contract never says that the run returns. | Same as A in practice: A *is* B plus `MainSpecB`. |
| C. A total contract (`HoldsT` with `a0 = if mainVerdict then 0 else 1`) | Functional total contracts (`WinOk`, measures) for every function on the path | Redoes `MainSpec`'s functional work under `HoldsT`. Not justified. |

A transfer through `sound_of_safe` for exit code `1` would avoid `of_holds`, but `sp1Ctx` hard-wires acceptance at `a0 = 0` (`Final/StartW.lean:43-45`), so it is more invasive. Use `of_holds`.

**Recommended statement** (trusted, beside `BoolVerdict`):

```lean
def CompleteVerdict (img : Image) : Prop :=
  ∀ words s, words.length < maxInputWords → Loaded img words s →
    ∀ program publicInput proof, decodeInput words = some (bytecodeWords program, publicInput, proof) →
      verify (bytecodeWords program) publicInput proof = true → ∃ n, Halts s n 0
```

If the user takes option (b) from Section 0, the exact form is `ExactVerdict`: `BoolVerdict` together with `v = 0 ↔ ∃ bc pi pf, decodeInput … ∧ ValidEncoding bc ∧ verify …`.

### 1.3 What the proof needs, end to end

1. **Final glue**: `of_holds` with windows, `halts_of_main_withPost`, and `rv64_completeVerdict(_w)` from `MainSpecW`, `MainSpecB` and `MainSpecCW`.
2. **`main`**: `MainSpecCW` (Section 4).
3. **`walk`/`verify_execution`**: a two-sided post (Section 2).
4. **Model completeness**: `verify (bytecodeWords program) pi pf = true → mainVerdictRust … = true`, i.e. `newRust` succeeds (from `validEncodingRust` of `bytecodeWords`) and `verifyExecutionRust` is `some` (`Comp` for `walkRust`, Section 6).

## 2. Contract direction along the path

The direction that matters is whether a post **cases on the Model and concludes about the binary** (complete) or **assumes something the binary did and concludes about the Model** (sound only).

**One-directional, needing a second contract:**

| function | contract | shape | what is needed |
| --- | --- | --- | --- |
| `main` (7) | `MainPost`, `Final/MainSpec.lean:31-33` | `a0 = 0 → Verdict` | `MainSpecCW` (Section 1.2). Keep `MainSpec`/`MainSpecW` as they are. |
| `walk` (42), `verify_execution` (214) | `Execution.Post`, `Spec/Walk/Execution.lean:30-32`, used by `specAl`, `Spec/Walk/ExecutionAl.lean:35-36`, and by `Table/Walk verifyExecution` (`notes/status.md:130`) | `ResultOkAt m' a → (verifyExecutionRust …).isSome` | `PostC : ResultOkAt m' a ↔ (verifyExecutionRust bc pi pf).isSome` (with `specAlC → specAl`). `walk` is class C with no proof (`notes/status.md:125`), so prove `specAlC` directly. Its `Err` exits are its callees' `Err` (each already exact, below) plus its own checks, which `announcedRust` mirrors. |

**One-directional by design and harmless** (the `Err` branch aborts through `handle_error`, which `MainSpecB` excludes on decodable input, and a partial contract never returns there): `RawVec.lean:47,76-80`, `VecReserveAligned.lean:30,41`, `Proof/Runtime/FinishGrowAT.lean:37`, `Spec/Runtime/TryAllocateIn.lean:8`, `TryAllocateInRv64.lean:9`.

**Model-guarded (`∀ v, Model = some v → binary = v`), sufficient for completeness.** Each Model caller binds the helper's `Option` (`let a ← dotRust …`, `Model/Bus.lean:322-386`), so a `none` makes the caller's Model `none` as well:

- `FoldRow.Post` (`Spec/Whir/FoldRow.lean:31`)
- `StackWeight.Post` (`Spec/Whir/StackWeight.lean:37`)
- `StackedOpening.lean:70` (`basisRust`)
- `EqAbove` (`Spec/Multilinear/EqAbove.lean:25`)
- `Dot` (:24), `EqEval` (:24)
- `Subspace` (`Spec/Whir/Subspace.lean:31,53,81,93`)
- `RingWeight` (`:28,49`)
- `LinearTranspose` (`Spec/Keccak/LinearTranspose.lean:26`)
- `Samples.Post` (`Spec/Transcript/Samples.lean:22`, a mirror that never fails, `sample_succeeds`, `Model/Transcript.lean:1311`)
- `ESumLaneW` (`Proof/Field/ESumLaneW.lean:64`)

None needs a second contract, provided no Model caller uses `getD` on these helpers (Section 7, risk 4). **Correction (finding D1, wave 8 track P7):** a Model-guarded callee is sufficient only where its caller proves the mirror answers from its own invariants. For the closure `evaluate_basis` (88, `StackedOpening.lean:70`), with only its one-directional contract a closure returning where `basisRust` fails would let `verify_whir` (74) return `Ok` where `verifyWhirRust` is `none`. Track P3q: `Proof/Whir/EvaluateBasisC` (`FnC`, `Table/WhirP8P3q3`) is two-sided where every claim's weight fits the point (`StackClaimsOk`, already in `EvaluateBasisB.PreB`); and `basisOk_of`'s hypotheses all hold at 74's entry (`ClaimsAt` and the count from `WhirPre`'s `BasisEnvAt`, `StackClaimsOk` from `CtxB.sc`, the scales' length from `CapT`; review of P3q, `basisOk_at_entry`), so 74 discharges `BasisOk` itself and 66 owes nothing for it.

**Exact, with `Err` pinned on the Model's `none`:**

- `Bytecode::new`: `Spec/Bytecode/New.lean`, `ResultBytecodeAt … (newRust ws)`.
- `build_layout`: `Spec/Layout/BuildLayout.lean` `ResultLayoutAt`, and `specR`.
- `read_ood`: `Spec/Whir/Transcript.lean:44-48`.
- `sample_queries`: `:62-66`.
- `verify_bus_balance`: `Spec/Bus/VerifyBusBalance.lean` `Post` (a `match`); use `specR`, `Spec/Bus/BusR.lean:49`.
- `table_sumcheck`: `Spec/Bus/TableSumcheck.lean:46`; `BusR.lean:64`.
- `ring_switch`: `Spec/Whir/RingSwitch.lean` `SwitchPost`.
- `verify_stacked_opening` and the `verify_whir` closure: `StepPost`, `Spec/Whir/StackedOpening.lean:89-93`; use `StackedOpeningAl`.
- `Transcript::merkle`: `Spec/Transcript/Merkle.lean:30`.
- `next_scalar`, `next_scalars`, `sumcheck`, `sumcheck_round_poly`, `grind_check`: `Spec/Transcript/*`, each a `match` on `run`.
- `finish`: `Spec/Transcript/Finish.lean:20`, an `↔`.
- `verify_layer`: `Spec/Keccak/VerifyLayer.lean:40`.
- `Bytecode::evaluate`, `multilinear_eval::<E>`, `induced_weight`, `GluedWeight::evaluate`: `ResultEAt` of the Model.
- `committed`: `Spec/Layout/Committed.lean:24`.
- `derive_config`: `Spec/Whir/DeriveConfig.lean:34`.
- `on_stack`: `Spec/Bus/OnStack.lean:37`.
- `whir_queries`, `qkeccak_slot`: an `Option` both ways.

No `…W`/`…F` functional contract in `Proof/` or `Table/` weakens these to `Ok → …`.

**Exact for a caller that forwards the slot, not for one that returns the payload in a register (finding F1, wave 8 track P7).** `verify_whir` (74) returns a failing niche-encoded callee's `VerifierError` (the slot's word at `+ 8`) as its own `Result<(), VerifierError>` in `a0`, whose `Ok` is that same niche `usize::MAX`, and `verify_stacked_opening` (66) returns 74's `a0`. The posts above pin the `Err` tag alone, so 74's `Err` is not shown to differ from its `Ok`. Second contracts add `Spec/Runtime/ErrPay.NotOk` (track P3q): `derive_config` (`DeriveConfigPE`), `read_ood` (`ReadOodPE`), `sample_queries` (`SampleQueriesPE`), `Transcript::merkle` (`MerklePE`), `sumcheck_round_poly` (`SumcheckRoundPolyPE`), `sumcheck` (`SumcheckPE`), `next_scalars` (`NextScalarsPE`, P6). A `Result<E, VerifierError>` callee needs none: `ResultEAt none` already says the payload is not the niche (`next`, `next_scalar`, `induced_weight`, `GluedWeight::evaluate`, both `multilinear_eval`s). `grind_check` returns its code in `a0`, which its callers branch on. `Subspace::new` returns no `Result`. `walk` stores the constant `-1` as its own `Err` tag at every error exit, so its callees' payloads do not decide its verdict. A grep for `isSome = true`, `Ok.tag →` and `ResultOkAt … →` finds only `Execution.lean:32` and the allocator rows above.

## 3. Classes C and D on the critical path

Open `Result`-returning rows on the path (`notes/status.md`), for which **no partial contract is written yet**:

- `verify_keccak` 60 (D, :202)
- `keccak::open` 139 (D, :204)
- `verify_gkr_grand_products` 152 (D, :141; the Model already has `Comp.verifyGkr`, `Model/Bus.lean:234`)
- the `GenericShunt`s 171, 172 (D, :88-89, inside `verify_gkr`) and 183 (D, :93, inside `build_layout`)

A `GenericShunt` over `Result` items stores the first `Err` as its residual. Its contract must state that residual exactly (`Err` recorded iff the Model's `mapM` fails), or `build_layout`'s and `verify_gkr`'s exact posts cannot be proved.

None of these is one-directional *by design*. They are unwritten, so writing them by the rule in Section 5 costs nothing extra.

The class-C rows `walk` 42, `verify_stacked_opening` 66, `verify_whir` closure 74, `verify_bus_balance` 48, `table_sumcheck` 54, `build_layout` 45, `Bytecode::new` 215 and `evaluate` 161 have exact specs, except `walk` (Section 2).

The other D rows reached from `walk` return no `Result`, so the Model-guarded form suffices for them: 23, 64, 159, 160, 206, 217, 218, 220. The same holds for C row 55.

## 4. The guest's decoder

`scope-mainspecB.md:38` argues that `main`'s reads match `readInput` (`EndStatement.lean:196-201`) step by step. Completeness needs nothing beyond that invariant, but needs it **stated as equality with `decodeInput`'s components**, not just as "decodes", at both `REJECT` exits:

- **`Bytecode::new` fails** (`main.rs:128-130`, right after reading `n` and `n` words). If `decodeInput words = some (bc, …)`, the slice passed equals `bc.map toBitVec`. This is the prefix lemma for the first `readList readK`, and the same fact `MainSpec`'s accept path needs for `BytecodeAt (newRust slice)`. `New.Post` is exact, so `Err` gives `newRust … = none`, so `mainVerdictRust = false` (`Model/Walk.lean:678-683`).
- **`verify_execution` returns `Err`** (`main.rs:153-156`). These are the same decoded objects as in `MainSpec`'s `Verdict` (`Proof/Walk/Verdict.lean`), with the same `ProofAl` obligation (`notes/status.md:112`). `PostC` gives `verifyExecutionRust = none`.

The abort exits (`main.rs:98,104,151`) are `MainSpecB`'s concern; a partial contract never returns there. **Recommendation:** prove `main` once with the post `MainPost ∧ PostC`, sharing every decoder lemma, rather than as two separate proofs.

## 5. Guidance rule for `W8common.md`

`W8common.md:39` already asks for two-sided contracts. Sharpened, ready to replace that bullet:

> **Write functional contracts so that a completeness theorem can reuse them.** Case on the Model and conclude about the binary: `match (Model.f …).run t with | some (v, t') => <Ok with v at sret> ∧ TranscriptAt … t' | none => <Err tag at sret>`, the form of `Spec/Bus/VerifyBusBalance.lean`'s `Post` and `Spec/Transcript/Finish.lean`'s `↔`. Never write the soundness-only form "binary `Ok` → Model `some`" (`Spec/Walk/Execution.lean:32`). For a function that returns a `Result`, pin the tag in **both** Model cases. For a function that returns a plain value whose mirror is `Option` (`none` only where the Rust panics), `∀ v, Model = some v → result = v` suffices: callers bind it, so the Model's `none` propagates. A `GenericShunt` (`collect::<Result<…>>`) states its residual exactly: `Err` stored iff the Model's `mapM` fails. If a post is one-directional anyway, say so in the defence (`one-directional: …`) and add its row to `campaign/scope-completeness.md`, Section 2.

**On the Model side**, every new mirror step gets a `Comp` lemma (`Model/Transcript.lean:1376`) next to its `SimR`, and `Comp.bind` (`:1383`) composes them.

## 6. Cost

**Binary side** (beyond `MainSpec`/`MainSpecB`):

| item | new lines | note |
| --- | --- | --- |
| `walk` `specAlC` | +300 to 800 over `specAl` | Each of about 15-20 `?` exits rewrites with the callee's exact `none`. Zero extra if `walk` (not started) targets `specAlC` from the outset. |
| `verify_execution` instance over `specAlC` | about 30 | a 2-instruction tail call |
| `main` `MainSpecCW` | +200 to 500 | shared with `MainSpec`'s proof |
| D rows 60, 139, 152, 171, 172, 183 | 0 extra | if written by the Section 5 rule |
| Final: windowed `of_holds`, post-generic `halts_of_main_with`, `rv64_completeVerdict(_w)` | 150 to 250 | |
| Trusted statement: `CompleteVerdict` (plus `ValidEncoding` under option (b)) | 15 to 40 | |

**Model side** (the bulk). `Comp` exists for about 570 lines' worth of steps (`Model/Transcript.lean:1369-1559`, `Model/Bus.lean:176-240, 734-790, 1114-1180`, `Model/Whir.lean:986-1080`, `Model/KeccakGkr.lean:904`). Missing, in `walkBodyRust`'s order (`Model/Walk.lean:261-287`):

| step | estimate |
| --- | --- |
| `announcedRust`/`buildLayoutRust` (converse of `SimR.announced`, `Model/Walk.lean:64`, plus layout `Rel` from the statement's side) | 300 to 600 |
| `commit`, `tablePhase`, `publicInput` wrappers | 150 to 250 |
| `keccakPhaseRust` (`verifyKeccak`, `open`) | 300 to 500 |
| `ringSwitchRust` | about 100 |
| `verifyStackedOpeningRust`: WHIR rounds and Merkle under `SimRoots` (a `CompRoots` variant) | 400 to 800 |
| `walkBody`/`walkRust`/`finish` assembly, and the converse of `runProof_of_simRoots` (`Model/Transcript.lean:1233`) | 250 to 400 |
| `validEncodingRust (bytecodeWords program)` and `mainVerdictRust` completeness | 200 to 400 |

The Model total is about 1.7k to 3k lines.

**Total: about 2.5k to 5k new lines, in 8 to 11 batches.**

**Order of work:**

1. **C0 design** (one batch, prototype first): `CompleteVerdict` (the user picks (a) or (b)); Final glue against `sorry`-free hypotheses (`MainSpecB`, `MainSpecCW`, Model completeness as hypotheses, as `rv64_boolVerdict_w` does); `Execution.PostC`/`specAlC`. **Land `specAlC` before `walk`'s proof starts.**
2. **Model `Comp`** (4-6 batches, parallel with the binary work): layout, then Keccak phase, then WHIR/Merkle with roots, then the walk assembly and the `runProof` converse, then `bytecodeWords` validity.
3. **Binary** (folded into the running `MainSpec` tracks): `walk` against `specAlC`, then `main` against `MainPost ∧ PostC`. The D rows by the Section 5 rule.
4. **Close**: `rv64_completeVerdict_w` from `MainSpecW`, `MainSpecB`, `MainSpecCW` and the Model theorem.

## 7. Risks

1. **Rust stricter than the statement** (the most serious). Completeness of the Model against the statement (`Comp`) will fail wherever the Rust rejects what the statement accepts. The known case is the bytecode encoding (Section 0); others could be `u64` arithmetic, range checks in `build_layout`/`walk` (`lib.rs:285-300`, `layout.rs:634-645`) against `buildLayout`'s ℕ checks, `finish`'s consumption checks, and `Sponge::absorb`'s assert, which the Model treats as a failure (`Model/Transcript.lean:13-14`).
   - Evidence that it is fine: `notes/non-vacuity.md:38-43` and the "Model mirror" section show the image answering `0`, with `mainVerdictRust = verify = true`, on four honest fixtures, and the differential fuzz in `formal/` compares the two verdicts on mutated proofs. Neither is a proof.
   - Mitigation: a pure-Lean `Comp` prototype of `announcedRust` and of `verifyStackedOpeningRust` in C0.
2. **`walk` proved one-directionally first.** A re-proof of 762 instructions costs 2 extra batches. Avoid it by landing `specAlC` now.
3. **`ValidEncoding` needs a trusted-statement decision.** `W8common.md` forbids statement changes. Option (a) adds only `CompleteVerdict` and reuses `bytecodeWords`; option (b) adds a transcription the reviewer must check against `bytecode.rs`.
4. **Hidden one-directionality in the Model.** A Model caller that consumes a helper's `Option` with `getD` instead of binding it would make a Model-guarded post insufficient. None was found in `Model/Bus.lean`; Keccak, WHIR and Layout should be grepped when their `Comp` is written.
5. **Size bound.** `CompleteVerdict` covers inputs below `2^16` words only. The fixtures are 16.7k to 38.7k words (`notes/non-vacuity.md:38-43`), but `notes/total-correctness.md:7` notes that some proofs in the abort study exceed `2^16` words. On those the theorem says nothing.
6. **Dependence on `MainSpecB`.** Completeness cannot be had without it: an accepted proof must not abort. Its open risks (`scope-mainspecB.md:221-227`: heap budget, `LayoutOk`, `StackClaimsOk`) are inherited unchanged.

## Addendum (coordinator, from the review of `verify_layer`)

`verify_layer`'s functional contract `FnTP` adds `c.point ≠ []` and `c.weights.length = 1600`. For completeness, `64 ∣ weights.length` would suffice instead of 1600, and pinning an empty vector's pointer to its alignment would remove `c.point ≠ []`. Its callee posts `ESumLaneW.PostF` and `LinearTranspose.Post` are one-directional but always defined at their sites (`atLocal_lacc`, `lt_some`).
