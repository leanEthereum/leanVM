# Scoping the `MainSpec` campaign (partial functional correctness of rv64mc's `main`)

Tree: `formal/rv64mc` on `formal/rv64mc-safety` at `95018714d`. Read-only study: no build was run, no tracked file edited. Paths are relative to `formal/rv64mc/` unless they start with `Rv64mc/`'s parent. Scripts and intermediate data for the recount are in this folder (`recount.py`, `cp.py`, `funcs.json`, `status_where.tsv`).

## 0. Summary

* **State.** Recounted from the tree: **A 94 functions / 3161 instructions (15.1%)**, **C 66 / 9758 (46.7%)**, **D 70 / 7969 (38.2%)**, 230 functions, 20888 instructions. This equals `notes/status.md` at `8ac1a6c36`: the 719 commits since touched the partial layer only by import consolidation (`git diff --stat 8ac1a6c36..HEAD -- Rv64mc/Table/{Bus,…,Whir,Transcript}.lean`: 19 insertions, 82 deletions, all `import` lines) and by `Spec/Runtime/Mem.lean`, `Spec/Hash/DigestWords.lean` (the copy fix). Of the 94 A, only 47 (1414 instructions) have no non-environment hypothesis; the other 47 rest on C contracts (`memcpy` 223 alone is a hypothesis of 19 of them).
* **Model.** Complete at the top: `Model.mainVerdictRust_sound` (`Rv64mc/Model/Walk.lean:685`) already proves that the Model's `main` verdict implies the statement's `verifyWith keccakF1600`, i.e. `Verdict`'s second conjunct, with axioms pinned. Every function the image runs has a Model mirror or is a list operation (Section 3). What is missing is on the machine side and in the specs, not the Model.
* **Reuse of the total work.** Logically, almost nothing transfers: a total contract gives a partial one only with `Windows` added to the precondition and only with no stopping state (`Core/HoldsOfHoldsT.lean:34`), and `MainSpec` has neither. The big total proofs carry no functional content at all (Section 2). Structurally, a lot transfers: the cut points, the frame invariants, the representation predicates (`VecT`, `FormT`, `FlushesFormT`, `TranscriptAtT`), the footprint and freshness lemmas, and the call-site facts, which were the dominant cost of the total campaign. A **hybrid target** (partial contracts with `Windows` in the precondition, "`MainSpecW`") would let partial proofs use all of that directly, at the cost of a new end theorem in place of `rv64_sound`'s `MainSpec` hypothesis (Section 2.4). That is the main decision to take before wave 1.
* **Estimate.** 136 functions, 17727 instructions, 338 loop back-edges, 12 non-A levels on the deepest chain. Specs: 70 to write (all D), at least 8 C specs or A preconditions known wrong or too narrow, to restate. At the total campaign's scale (8 waves W1 to W8a, 57 worker batches, 4 to 6 tracks, about 137k proof lines for 229 functions): **about 55 to 75 batches, 9 to 13 waves, 100k to 160k new lines** on the windows-free route, perhaps 25 to 35% less on the hybrid route. The top eleven functions (walk, verify_bus_balance, verify_whir, verify_keccak, verify_layer, verify_gkr_grand_products, table_sumcheck, build_layout, tables, flushes_keccak, main) are about 6400 instructions and, by the total campaign's record, about half of the effort.
* **Top risks.** (1) Wrong or drifted specs, already demonstrated eight times; (2) value preservation through heap reasoning, redone in the partial vocabulary; (3) the functional algebra of the WHIR opening, the bus GKR and the Keccak GKR, with the transcript state threaded exactly through every call.

## 1. Current state

### 1.1 The goal and what consumes it

* `MainSpec env p i need := ∀ words, Holds env p i need (MainPre env words) (MainPost words)` (`Rv64mc/Final/MainSpec.lean:36-37`), `MainPost`: `r' .x10 = 0 → Verdict words` (`:31-33`). `MainPre` has the input words, their count in `a0`, `NEXT = heapStart` (`:25-28`); no `Windows`, no length bound beyond `inputCapacity`.
* `Verdict words := ∃ bytecode publicInput proof, decodeInput words = some (…) ∧ verify bytecode publicInput proof = true` (`Rv64mc/Bridge.lean:28-30`); `decodeInput` and `verify` (`verifyWith (m := Id) keccakF1600`, the statement's verifier) are trusted (`Rv64mc/EndStatement.lean:204`, `:212`).
* Consumers: `rv64_sound` (`Rv64mc/Final/End.lean:99`), `rv64_safeVerdict` (`Rv64mc/Final/Headline.lean:26-28`, with `MainSpecT`) and `rv64_boolVerdict` (`:53-54`, with `MainSpecB`). `HaltsSafely image` is unconditional (`Final/HaltsSafelyImage.lean`).

### 1.2 Recount

Method: every theorem of the eleven partial `Table` modules (`Rv64mc/Table/{Bus,Bytecode,Field,Hash,Keccak,Layout,Multilinear,Runtime,Transcript,Walk,Whir}.lean`, the ones not of the total `…T*.lean` family; `CopyScratch.lean` holds refutations only) was mapped to the `Idx.<Module>` it concludes for (`recount.py`): 94 targets, minus `Walk.rv64_sound_of_main` (a consumer of `MainSpec`, not a proof of it), plus `samples` (132, stated with the literal index, `Table/Transcript.lean:84`) and `_start` (`Final/Start.lean:22`) gives exactly the 94 A rows of `notes/status.md`, same set. C and D: every `Spec/**` file named by `status.md`'s C rows still exists; no new `Spec/**` file was added since `8ac1a6c36` except `Spec/Runtime/MemT.lean` (a total spec). So:

| class | functions | instructions | loop back-edges |
| --- | --- | --- | --- |
| A, proved at the image | 94 | 3161 | 23 |
| of which no open hypothesis but environment facts | 47 | 1414 | |
| of which resting on a C contract | 47 | 1747 | |
| C, a `Spec/**` contract only | 66 | 9758 | 200 |
| of which with a partial proof started | 2 (`main` 7, `counting_sort::<usize>` 219) | 417 | |
| D, nothing | 70 | 7969 | 138 |
| total | 230 | 20888 | 361 |

The A theorems' non-environment hypotheses (the C contracts they wait on): `memcpy` 223 (19 functions: the 13 `grow_one`s, `do_reserve`, `grow_amortized`, `finish_grow`, `Digest::halves`, `Digest::words`, `memcpy` 227), `memset` 224, `memmove` 225, `Vec<E>::reserve` 38 (`linear_transpose`, `selector_point`, `samples`), `Sponge::new` 213 (`Transcript::new`), `Scaled::new` 96 (`Scaler::new`), `induced_weight` 97 (`GluedWeight::evaluate`), `ring_weight` 103 (`RingWeight::evaluate`, `StackWeight::evaluate`), `eq_above` 101, `stack_point` 131 (`on_stack`), the drops 71 and 72 (`drop Layout`), `walk` 42 (`verify_execution`), `MainSpec` (`_start`). The data facts (`clmul table`, query tables, `n_constraints`, `count_columns`, `linear_transpose`'s tables) are discharged at `env` for the total side (`Final/EnvFacts.lean`); the partial side states some as `DataRef.Words`, which `DataRef.Words.of_data` gives, so these should cost a few lines each.

The full per-function table (230 rows: class, size, loops, level, total-proof size, open hypotheses, non-A callees) is Appendix A.

### 1.3 C contracts known false, unprovable or too narrow

| function | problem | evidence |
| --- | --- | --- |
| `memcpy` 223, `memmove` 225 | the original `MemcpySpec`/`MemmoveSpec` were false (the templates keep scratch below the entry's stack pointer); corrected to keep only bytes apart from that stack and to ask `CopyApart`; still unproved, no refuting run found | `notes/status.md:18`, `Table/CopyScratch.lean`, `campaign/defences/runFixCopy.md:15-61` |
| `Digest::words` 144 (A) | its partial `spec` was false for a digest overlapping `[top-16, top)`; now asks the digest apart from that stack, so every caller must show it | `notes/status.md:18`, `runFixCopy.md:61` |
| `keccak_hash` 122, Merkle 119-121, `Input::digest` 5 | `DigestPost`'s `ByteFrame` keeps every byte outside the output, the callee's own stack included: suspect for the same reason as `memcpy` | `notes/status.md:19` ("To check") |
| `multilinear_eval::<K>` 59 | unprovable as stated: the image's copy is specialized to `walk`'s call and takes two `K`s and one `E` by value, `Pre` reads slices | `notes/status.md:263` |
| `ring_coefficients` 133, `ring_target` 134 | preconditions read the wrong registers (`f`'s length is compiled in; `g` is `(a2, a3)`, not `(a3, a4)`; likewise for `ring_target`) | `notes/total-status.md:169`, `:171` |
| `dot` 28, and the same reading owed for `eq_eval` 98, `poly_eval` 108, `index_mle` 156, `padding_weight` 164, `ring_psi` 135 (all A) | `Dot.Pre` asks `Live` (a heap object), unsatisfiable at four image call sites that pass stack slices (`verify_bus_balance::{closure#2}` steps 47/80/99, `verify_keccak` step 578): second partial contracts needed, as the total side added (`DotOwnT`, `EqEvalOwnT`, …, `OwnSliceT`) | `campaign/backlog.md:14`, `notes/total-status.md:35` |
| `ColumnClaim::on_stack` 130 (A) | rests on `stack_point`'s partial spec, which is not an environment fact | `notes/total-status.md:174` |

Expect more: the C specs were written before the total campaign read every call site, and the total campaign found a mismatch roughly every fourth time it checked one.

## 2. Can the total work be reused?

### 2.1 What the bridges say

* **Total to partial**: `HoldsT.holds` (`Rv64mc/Core/HoldsOfHoldsT.lean:34`) gives `Holds … (fun regs m => Pre regs m ∧ Windows env (regs .x2) m) Post Out` from a `HoldsT` **with the default (empty) `Stop`**. Two obstacles for `MainSpec`: (a) `Windows` stays in the precondition and "a partial contract whose precondition does not give it does not follow" (the module docstring, `:9-11`); `MainPre` has no `Windows`, nor do the 66 C specs or the 94 A contracts. (b) Nearly every verifier function's total contract has `Stop := AbortStop` (`Core/AbortStop.lean:21`); `holds` does not take it (`TContract.contract`, `Total/ToContract.lean:116`, needs the stop states safe in `sp1Ctx`, which is true of the halt with `a0 = 2` but not proved). `backlog.md:10` records the same conclusion for `memcpy`: `Table/MemT.lean:44` (`memcpyHolds`) is `memcpy`'s partial contract under the total precondition with `Windows`, and it does not give `MemcpySpec`.
* **Partial to total**: `HoldsT.of_holds`, `of_holds_code`, `of_holds_post` (`Core/HoldsTOfHolds.lean:44`, `:59`, `:74`) combine a partial contract with a total one. This is the direction the total campaign used (`Proof/Field/KInvT.lean:232`, `Proof/Bytecode/IsValidEncodingT.lean:7`, `Final/HoldsTOfHoldsUse.lean`): safety proved separately, the functional postcondition taken from the partial proof. Once a partial `MainSpec` exists, `of_holds` with `MainSpecT` gives the functional total contract for free.
* `Final/HoldsTWitness.lean` only guards that `HoldsT` is satisfiable and excludes other system calls; `Final/Transfer.lean`'s `halts_of_total` (`:142`) is generic in the exit predicate `H : Word → Prop`, which matters for the hybrid route below.

### 2.2 What the total proofs contain

* **For the 94 A functions** the total proofs are ports of the partial ones: `DotT` "The partial proof (`Dot.lean`) ported by `rv_autoT`: its loop … is `Total.loop` … (`LoopInv`, the partial `Inv` and the code map kept)" (`Proof/Multilinear/DotT.lean:4-8`); `SelectorPointT` likewise (`Proof/Multilinear/SelectorPointT.lean:9-12`), and `LinearTransposeT`, `EqEvalT`. A port is about 40 to 80% of the original (`SelectorPoint` 527 lines, its port 207; `LinearTranspose` 1033, port 496; `Dot` 127, port 101).
* **For the 136 C/D functions** the total proofs were written from scratch for safety only, and contain no functional content. Model references in the largest: `Proof/WalkT/` (10740 lines): only `Model.digestHalvesRust`, `digestWordsRust`; `Proof/Bus/BusBalT/` (11695): only `Model.limbs`, `ofLimbsW`; `Proof/Bus/GkrT/` (3273): `grindingBitsRust`; `Proof/Whir/VerifyWhirT/` (9826): `eMul`; `Proof/Keccak/VerifyKeccakT/` (4306): `baseMul`; `Proof/Layout/BuildLayoutT/` (4893), `Proof/Bus/TableSumcheckT/` (3835), `Proof/MainT/` (3285): none. `WalkT.specT` has `PostT := True`; `notes/total-status.md:148-188` ("Owed by contracts already total") lists, function by function, the functional facts every total contract leaves out (values of vectors, transcript states, lengths, which result a check chose).
* Exceptions where a total contract already carries the partial postcondition: `PowersT` (`Powers.Post`, `Proof/Field/PowersT.lean:47-48`, with no partial proof before), `EqAboveT` (`EqAbove.Post`, `Proof/Multilinear/EqAboveT.lean:42-44`), `ScalerNewT` (over `Scaled::new`'s partial spec), `ExtendDesugaredWT` (the pushed weights, not values), `KInvT`, `IsValidEncodingT`, `SelectorPointT`. Under the windows-free route even these give no `Holds` (2.1); under the hybrid route `powers` 53 and `eq_above` 101 become A at once.

### 2.3 So: strengthen or rewrite?

A function's partial proof cannot be obtained by strengthening its total proof in place: the total parts are stated as totality of fixed invariants (`Part`, `Goes`, `Proof/WalkT/Cuts.lean:1-25`), proved by `rv_symT` over `HoldsT`, with callee contracts that drop the postconditions. A partial proof with functional facts needs new statements in either world. What is reusable without change is everything that is about memory rather than about totality:

* the **cut points** and the part decomposition (designing them was the expensive part of `walk`, `verify_bus_balance`, `verify_whir`, `build_layout`: ten worker defences for `walk` and `main` alone, `campaign/defences/runW7f*`, `runW7g*`, `runW7h`, `runW7i*`);
* the **frame invariants** (`BaseM`, `SavedT.MemOk`, `Saved`), the keep lemmas across calls and stores, the sealed-call pattern;
* the **representation and footprint vocabulary**: `VecReprT` (`BufT`, `RawVecT`, `VecT`), `FormReprT`, `FlushesFormT`, `FFoot`, `Grows`, `NewV`, `Fresh40`, `TranscriptAtT`, `OpeningsT`, `RowsT`. Partial functional proofs need the same apartness and freshness facts to show that a value written earlier survives later allocations and stores, plus the contents;
* the **call-site facts** recorded in `notes/total-status.md` (obligations and where each argument lies).

All of these are stated in the total world: they mention `Windows`, `InWin`, `WinOk` or live under `HoldsT`. A windows-free partial proof would restate them without windows (the partial vocabulary in `Spec/*/Repr.lean` is much thinner). That is the windows-free route's main cost.

### 2.4 Recommended: decide the target first

Two routes, both sound, both keep the trusted statement unchanged:

1. **Windows-free, literal `MainSpec`.** Every partial contract as the existing specs are written. Reuses the 94 A contracts and 66 C specs as they stand; gives `Sound image` for every input length (`rv64_sound` unchanged). Re-derives in the partial vocabulary all memory reasoning the total campaign did.
2. **Hybrid, `MainSpecW`**: partial contracts whose precondition adds `Windows env (regs .x2) m` (the existing windows-free contracts imply these, so all A contracts and C specs still serve). Then (a) a partial proof may use any callee's total contract through `HoldsT.holds` (after two small lemmas: an `AbortStop`-tolerant `holds`, since an abort halts with `a0 = 2` which no accepting run reaches, and a variant keeping the code map in the postcondition, to re-establish `Windows` after a call), together with the callee's partial functional contract (a conjunction lemma for `Holds`, also small); (b) the total vocabulary and keep lemmas apply directly; (c) `powers` and `eq_above` are A at once. Cost: a new `MainSpecW`, and new end theorems `rv64_sound_w : MainSpecW … → Sound image` (through `_start`: the loaded state satisfies `Windows` at `stackTop`, which `Final/EndT.lean:57` `env_windows` and `StartT` already show for the total side) and `rv64_safeVerdict_image`, `rv64_boolVerdict_image` (with `MainSpecB`). These are new modules beside the old ones, but they replace `MainSpec` as the hypothesis the README and `EndStatement.lean`'s docstring name, so it is a design decision for the user, not a worker's.

   A third variant, a functional total contract of `main` (`MainPostT ∧ (a0 = 0 → Verdict)`) proved bottom-up as `HoldsT`, would reach `SafeVerdict` through `halts_of_total`'s `H` (generalizing `Final/StartT.lean:47-52` `totalWith`, which fixes `MainPostT`), but only for inputs under `2^16` words and with totality obligations on every functional part. Partial-then-`of_holds` (route 2) gets the same theorem with less work.

I would take route 2 unless `Sound` for windows-free states is wanted for its own sake; the estimate below gives both.

## 3. The model side

* **Complete at the top.** `verifyExecutionRust` (`Rv64mc/Model/Walk.lean:289`) is the mirror of `verify_execution` from `Transcript::new(…, checked = true)`; `walkRust_sound` (`:655`) proves that where it returns `some`, `verifyWith keccakF1600 words publicInput proof = true`, from `newRust` (`Bytecode::new`) on the statement's words and leaf indices below `2^64`; `mainVerdictRust` (`:678`) is the guest's verdict, and `mainVerdictRust_sound` (`:685`) its soundness, axioms pinned (`:697-701`). The phase-by-phase simulations (`SimR.readOod`, `Sim.tablePhase`, `Sim.publicInput`, `SimR.keccakPhase`, `onStack_rel`, `SimRoots.walkBody`, `:296-600`) are proved. `Model/Extra/Main.lean` has the reader lemmas `main`'s proof needs (`decodeInput_of_runs`, `readMany_readK`, `readOpening_of`). No `sorry` in `Rv64mc/`.
* **`Verdict` versus `crates/verifier`.** `Verdict` is stated with the statement's verifier, not with the Rust; the rv64mc chain proves image ⇒ statement directly, so the semantics of `Verdict` are `Statement/LeanVmVerifier.lean`'s, and its agreement with `crates/verifier` matters only for interpreting the result (it is checked by `formal/`'s differential tests). Partial correctness needs only the soundness direction, which is the direction `walkRust_sound` proves.
* **Specs are stated against the Model.** E.g. `Spec/Walk/Execution.lean:30-32` (`ResultOkAt → (Model.verifyExecutionRust bc pi pf).isSome`), `Spec/Bus/VerifyBusBalance.lean:26-28` (`match (Model.verifyBusBalanceRust l bc).run t`), `Spec/Whir/StackedOpening.lean` (`Model.verifyStackedOpeningRust`, `Model.verifyWhirRust`). Transcript-touching specs thread a `Model.TState`.
* **Mirrors exist for every D function's semantics**: layout (`buildLayoutRust`, `tablesRust`, `flushesKeccakRust`, `flushesArithRust`, `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`, `layoutLimbRust`, `keccakCellLanesRust`, `jumpConstraintsRust`, `columnKappasRust`, `stackRust`, `stackedBlocksRust`, the `Flushes` steps `pair`, `stateDerived`, `stateStep`, `counted`, `memory`, `memoryIf`, `memoryCols`, `bytecode`, the `Form` ops `addScaledRust`, `addRust`, `formSumRust`, `formEvaluateRust`); bus (`busLayoutRust`, `verifyGkrRust`, `frameworkRust`, `blockFormRust`, `sideRust`, `tableSumcheckRust`); Keccak GKR (`verifyKeccakRust`, `verifyLayerRust`, `openRust`, `instanceWeightsRust`, `linearTransposeRust`); bytecode (`groupByWordRust`, `blockMembersRust`, `countingSortRust`, `newRust`, `evaluateRust`). (Full list: `grep -hoE '^(def|structure) …' Rv64mc/Model/*.lean`.)
* **Missing pieces** (none blocks the soundness theorem; each is per-function spec work):
  * the thirteen `E::sum` closure instances (18, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, and 30's spec) and the iterator adapters (`GenericShunt` 171, 172, 183, 212; `try_map` 153; `try_from_fn` 142; the `counting_sort` closures 220): no mirror of their own; their specs must state the sum or list the caller's mirror computes inline, matching how the compiler split them;
  * the `Vec` runtime (`clone` 55, 165, 168; `from_elem` 58, 84, 159, 160; `concat` 87, 110, 199; `spec_extend` 106, 202; `from_iter` 141, 143; `extend_trusted` 176; `extend_desugared` 64): list semantics, a generic contract each;
  * specialized copies whose machine interface differs from the Rust signature: `multilinear_eval::<K>` 59 (values, not slices), `ring_coefficients`/`ring_target` (compiled-in lengths), `walk` with `checked` folded to `true` (already handled), `vec![form; 3]` 159 with the count folded. The specs, not the mirrors, must follow the image.

## 4. Critical path and estimate

### 4.1 Levels (bottom-up along `campaign/cg.json`)

Level `L` of a non-A function is the length of the longest chain of non-A functions ending at it (A functions are free). From `cp.py`:

| level | functions | instructions | main members |
| --- | --- | --- | --- |
| 1 | 22 | 1895 | `xor_block` 123, `memmove` 225, `memcpy` 223, `memset` 224, `fold_row` 83, `Input::digest` 5, `try_allocate_in` 3, drops 69 72, `keccak_cell_lanes` 208, `jump_constraints` 148, `bus::{closure#2}` 158, seven `E::sum`s |
| 2 | 26 | 1698 | `keccak_f` 114, `derive_config` 75, `ring_weight` 103, `Subspace::at` 79, `powers` 53, `try_allocate_in` 37, the seven `reserve`s, `clone` 55 165, `Flushes::pair` 200, `Form::evaluate` 146 |
| 3 | 28 | 2970 | `group_by_word` 218, `add_scaled` 163, `subspace_roots` 126, `column_kappas` 181, `sample_queries` 77, `keccak_hash` 122, `instance_weights` 140, `stack_offsets` 174, `ring_coefficients` 133, `ring_target` 134, `novel_basis` 116, `Sponge::new` 213, `eq_above` 101, `state_derived` 194 |
| 4 | 19 | 1645 | `Scaled::new` 96, `bus_layout` 150, `stack` 182, `block_members` 217, `hash_pair` 121, `next_scalars` 44, `Subspace::new` 76, `ring_switch` 61, `extend_trusted` 176, `concat`s |
| 5 | 14 | 1445 | `sumcheck_round_poly` 107, `Bytecode::new` 215, `multilinear_eval` 90 59, `MerklePath::root` 119, `induced_weight` 97, `eq_kernel` 137, `counted` 198, `Form::sum`s, `stack_point` 131 |
| 6 | 9 | 773 | `Transcript::merkle` 78, `sumcheck` 85, `Flushes::bytecode` 195, `layout_limb` 209, `Bytecode::evaluate` 161, `memory` 197, `memory_if` 210, `extend_desugared` 64 |
| 7 | 7 | 3051 | `verify_whir` 74, `table_sumcheck` 54, `verify_layer` 138, `verify_gkr_grand_products` 152, `flushes_keccak` 187, `keccak::open` 139, `memory_cols` 196 |
| 8 | 7 | 2470 | `verify_bus_balance` 48, `verify_keccak` 60, `flushes_arith` 188, `flushes_deref` 190, `flushes_jump` 191, `flushes_set` 189, `verify_stacked_opening` 66 |
| 9 to 12 | 4 | 1780 | `tables` 175, `build_layout` 45, `walk` 42, `main` 7 |

**Critical path by depth** (12 functions, 2615 instructions): `memcpy` 223, `Vec<usize>::clone` 165, `Vec<Form>::spec_extend` 202, `<[&[Form]]>::concat` 199, `Flushes::counted` 198, `memory` 197, `memory_cols` 196, `flushes_arith` 188, `tables` 175, `build_layout` 45, `walk` 42, `main` 7: the layout chain. **Heaviest path by instructions** (10 functions, 3385): `memcpy` 223, `keccak_f` 114, `next_scalars`' iterator 212, `next_scalars` 44, `sumcheck_round_poly` 107, `sumcheck` 85, `verify_gkr_grand_products` 152, `verify_bus_balance` 48, `walk` 42, `main` 7: the transcript and bus chain.

The partial methodology proves a function over its template from its callees' **specs** as hypotheses (`Proof/**` `ok`), instantiating later in `Table`. So levels need not be sequential once specs are fixed: 56 of the 66 C functions (5648 instructions) have every callee already specified (A or C) and could start now; the other ten wait on a D callee's spec (`stack_point` 131 on `concat` 87; `Bytecode::evaluate` 161 on `E::sum` 23; `sumcheck_round_poly` 107 on `concat` 110; `novel_eval` 80 on `E::sum` 18; `table_sumcheck` 54 on 84, 145, 146; `verify_whir` 74 on 84, 86, 87; `verify_bus_balance` 48 on twelve; `build_layout` 45 on six; `walk` 42 on 64, 60; `Bytecode::new` 215 on 217). The real critical path is therefore **spec stability**: a spec found wrong at level `k` invalidates proofs above it.

### 4.2 The hardest functions

| subsystem | functions (instr) | why hard |
| --- | --- | --- |
| WHIR opening | `verify_whir` 74 (928, 15 loops), `verify_stacked_opening` 66 and closures 86, 88, `derive_config` 75, `sample_queries` 77, `Subspace` 76 79 116 126 80, `fold_row` 83, `ext_row` 82, `induced_weight` 97, `read_ood` 47, ring switch 61 103 133 134 (about 2900) | the level loop, the round loop and the query loop all thread `TState`; values through `ext_row`/`fold_row` per query; total proof 9826 lines for 74 alone |
| sumchecks | `sumcheck` 85, `sumcheck_round_poly` 107, `next_scalars` 44 and 212, `table_sumcheck` 54 (517, cut into ~16 parts) | exact transcript state per round; `table_sumcheck` also evaluates the constraint `Form`s (`Form::evaluate`, `Table::constraints`) and chooses a terminal result |
| Keccak GKR | `verify_keccak` 60 (626, 24 loops), `verify_layer` 138 (481, ~50 total parts), `open` 139, `instance_weights` 140, `multilinear_eval` 90 59, shunt 172 | the most loops of any function; layer-by-layer claims over `E` with RMFE embed/project tables; `multilinear_eval::<K>`'s spec must be restated first |
| bus | `verify_bus_balance` 48 (949, 16 loops, 0x480-byte frame, total proof 12035 lines), `verify_gkr_grand_products` 152 (462), `bus_layout` 150, closures 155 158, `try_map` 153, `on_stack` 130 | the largest function; three tables' side loop, the block loop, the forms; the GKR layer loop |
| Merkle | `MerklePath::root` 119, `hash_leaf` 120, `hash_pair` 121, `Transcript::merkle` 78, under `keccak_hash` 122, `xor_block` 123, `keccak_f` 114 | modest size, but byte-level (`setByte` stores the executor does not see through, `notes/proof-cost.md` "Memory") and `DigestPost`'s suspect frame |
| layout | `build_layout` 45, `tables` 175 and the 40-odd `Flushes`/`Form` functions (about 5500) | functionally simple (sizes and constraint forms) but the heap structure (vectors of vectors of `Form`s) is what cost the total campaign 30k+ lines; values must now be tracked through every clone and concat |

### 4.3 Estimate

Calibration: the total campaign proved 229 functions in 8 waves (briefs `taskW1a` to `taskW7e`, `W8a`; 57 batch defences in `campaign/defences/`), 4 to 6 tracks, batches of 4 to 12 functions (`campaign/PARALLEL.md`, "Starting a worker"), about 137k non-blank lines of `T` proofs; of which roughly 115k to 125k for the 136 C/D functions (Appendix A's column; `verify_whir`, `build_layout`, `table_sumcheck` were not parsed there and add about 18k). The partial A proofs (94 small functions) took 10.6k lines; a functional proof is 1.3 to 2.5 times the size of its total port where both exist (2.2).

| item | windows-free route | hybrid route |
| --- | --- | --- |
| functions to prove | 136 (17727 instr, 338 back-edges) | 134 (`powers`, `eq_above` free) |
| specs to write | 70 (D) | 70 |
| specs or A preconditions to restate | at least 8 (1.3), plus second contracts for the `Live` leaves | same |
| new proof lines | 100k to 160k | 70k to 115k |
| batches | 60 to 75 | 50 to 65 |
| waves (5 tracks) | 11 to 13 | 9 to 11 |
| Final work | none (`rv64_sound` as is) | `MainSpecW`, `rv64_sound_w`, headline theorems over it, the three bridge lemmas (a few hundred lines) |

The top eleven functions are about 6400 instructions; by the total record (`walk` and `main` alone took ten defences) count them as 25 to 35 of the batches. Uncertainty is mostly in risk 1 below: each wrong spec found late costs a re-proof of everything above it.

### 4.4 Proposed first wave (leaves first, can start now)

Before any track: **decide windows-free versus hybrid** (2.4); on the hybrid route, a 1-batch infrastructure track writes `HoldsT.holds` for `AbortStop`, its code-kept variant, `Holds` conjunction, `MainSpecW` and `rv64_sound_w` (so that the end of the chain is known to close), and instantiates `powers`, `eq_above` as A.

| track | functions (instr) | unblocks |
| --- | --- | --- |
| **P1 copies and allocation** | `memcpy` 223 (port `Proof/Runtime/MemcpyT` without `Windows`/`WinOk`, as `notes/status.md:18` and `backlog.md:10` say; on the hybrid route reuse it directly), `memmove` 225, `memset` 224, `try_allocate_in` 3 and 37, the generic `reserve` (38, 115, 117, 124, 169, 173, 178), drops 69, 72, then 71 | 19 A theorems on `memcpy`, 3 on `reserve`, `drop Layout`; everything that grows a vector |
| **P2 Keccak and sponge** | `xor_block` 123 (430, no loops), `keccak_f` 114, `keccak_hash` 122 (first settle `DigestPost`'s frame by a concrete run, `Core/LocalRun.lean`), `Sponge::new` 213, `Input::digest` 5 | `Transcript::new` (A), Merkle, `Bytecode::new`, `main`'s digest |
| **P3 field sums and small WHIR leaves** | the `E::sum`s with all callees A (18, 26, 27, 29, 30, 31, 33, 34: specs for the D ones), `fold_row` 83, `ring_weight` 103 (unblocks `RingWeight::evaluate`, `StackWeight::evaluate`), `Subspace::at` 79, `derive_config` 75 | `novel_eval`, `induced_weight`, `GluedWeight::evaluate`, `verify_whir`'s leaves |
| **P4 spec audit (no proofs)** | restate `multilinear_eval::<K>` 59, `ring_coefficients` 133, `ring_target` 134; second partial contracts of `dot`, `eq_eval`, `poly_eval`, `index_mle`, `padding_weight`, `ring_psi` over stack slices; write the D specs of levels 1 to 3 (`keccak_cell_lanes` 208, `jump_constraints` 148, `bus::{closure#2}` 158, `GenericShunt` 183, `Vec` runtime 55 165 168 58 84 159 160, `Flushes::pair` 200, `Form::evaluate` 146, `Table::constraints` 145, `add_scaled` 163, `group_by_word` 218); check each at every call site (`campaign/scripts/sites2.py`) against the total campaign's recorded call-site facts | every later track; the ten blocked C functions |
| **P5 layout leaves** (after P4's specs) | `keccak_cell_lanes` 208, `jump_constraints` 148, `Flushes::pair` 200, `Form::evaluate` 146, `Table::constraints` 145, `column_kappas` 181 | the layout chain, the critical path by depth |

Do not start the level-7+ functions (74, 54, 138, 152, 48, 60, 45, 42) in wave 1: their callee specs are the ones most likely to move.

## 5. Top three risks

1. **Specs that are wrong for the image.** Eight known (1.3); every one was found only when a proof or a call site forced the question. The C specs predate the total campaign's call-site reading, the 70 D specs do not exist, and partial proofs take callee specs as hypotheses, so a wrong spec is invisible until its own proof fails, after its callers were proved against it. Mitigation: a spec audit track first (P4), each spec checked at every call site and, for leaves, by concrete runs (`Core/LocalRun.lean`, the `CopyScratch` technique); prove bottom-up in the risky subsystems rather than in parallel against unproved specs.
2. **Value preservation through the heap.** The total campaign's dominant cost was freshness and footprints (the `Flushes` builders, `tables`, `build_layout`, `verify_bus_balance`'s claims buffer `FreshC` "found false of the binary", `defences/runW7f-d.md:159`). Partial functional proofs need the same facts plus the contents (`CloneT`, `ColumnClaimT` posts omit the copied bytes, `backlog.md:12`; `notes/total-status.md:153-188`). On the windows-free route this vocabulary is rebuilt; the hybrid route avoids most of that.
3. **Functional algebra with exact transcript threading** in the WHIR opening, the bus GKR and the Keccak GKR: each transcript call's post must give the exact `TState`, each loop invariant a Model fold matching the compiled loop (which the compiler may split, fuse or specialize, e.g. the `GenericShunt` and `E::sum` closures, `multilinear_eval::<K>`), and the Model mirrors must be rearranged where their structure differs from the code. The Model is proved sound, but not shaped for the machine proofs everywhere; expect bridging lemmas per big function.

Secondary: the executor's limits on byte stores (`notes/proof-cost.md`, "Memory": `setByte` not seen through by later loads) for Keccak and Merkle; build memory (keep Lean processes within the host's cap; `lean-slot.sh`).
## Appendix A: every function, recounted

Columns: index (`Gen/index.tsv`), partial class, instructions, loop back-edges (`cg.json`), non-A level `L` (longest chain of non-A functions below and including it; 0 for A), lines of its total proof modules (rough, from `total-status.md`'s module column; 0 where the column could not be parsed), where the partial fact lives, open hypotheses of the A theorem or note, non-A callees.

| # | cls | instr | loops | L | T lines | function | where | open / note | non-A callees |
|---|---|---|---|---|---|---|---|---|---|
| 0 | A | 10 | 0 | 0 | 0 | `_start` | Final/Start `ok`, at the image in Final/End `rv64_sound` | MainSpec (7) |  |
| 1 | A | 4 | 1 | 0 | 60 | `verifier_rv64::halt` | Table/Runtime `halt` | none |  |
| 2 | A | 2 | 0 | 0 | 92 | `__rustc::rust_begin_unwind` | Table/Runtime `rustBeginUnwind` | none |  |
| 3 | C | 47 | 1 | 1 | 177 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier_rv64` | TryAllocRv64Spec | - |  |
| 4 | A | 12 | 0 | 0 | 89 | `<verifier_rv64::Input>::word` | Table/Runtime `inputWord` | none |  |
| 5 | C | 92 | 0 | 1 | 444 | `<verifier_rv64::Input>::digest` | InputDigestSpec | - |  |
| 6 | A | 17 | 0 | 0 | 78 | `<verifier_rv64::Bump as core::alloc::global::GlobalAlloc>::alloc` | Table/Runtime `alloc` | env |  |
| 7 | C | 287 | 7 | 12 | 3285 | `main` | MainSpec (Final/MainSpec); partial proof: Proof/Walk/Main{Base,Entry,S | - | 3,215,5 |
| 8 | A | 5 | 0 | 0 | 92 | `alloc::raw_vec::handle_error` | Table/Runtime `handleError` | none |  |
| 9 | A | 2 | 0 | 0 | 92 | `alloc::raw_vec::capacity_overflow` | Table/Runtime `capacityOverflow` | none |  |
| 10 | A | 2 | 0 | 0 | 92 | `<alloc::vec::Vec<_, _>>::remove::assert_failed` | Table/Runtime `removeAssertFailed` | none |  |
| 11 | A | 2 | 0 | 0 | 92 | `<alloc::vec::Vec<_, _>>::split_off::assert_failed` | Table/Runtime `splitOffAssertFailed` | none |  |
| 12 | A | 2 | 0 | 0 | 92 | `core::panicking::assert_failed_inner` | Table/Runtime `assertFailedInner` | none |  |
| 13 | A | 2 | 0 | 0 | 92 | `core::panicking::panic_fmt` | Table/Runtime `panicFmt` | none |  |
| 14 | A | 3 | 0 | 0 | 92 | `core::panicking::assert_failed::<usize, usize> @core` | Table/Runtime `assertFailedUsizeUsize` | none |  |
| 15 | A | 2 | 0 | 0 | 92 | `core::slice::index::slice_index_fail` | Table/Runtime `sliceIndexFail` | none |  |
| 16 | A | 2 | 0 | 0 | 92 | `core::panicking::panic_bounds_check` | Table/Runtime `panicBoundsCheck` | none |  |
| 17 | A | 2 | 0 | 0 | 92 | `core::panicking::panic_nounwind_fmt` | Table/Runtime `panicNounwindFmt` | none |  |
| 18 | D | 62 | 1 | 1 | 166 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | - | - |  |
| 19 | A | 8 | 0 | 0 | 30 | `verifier::field::base_mul` | Table/Field `baseMul` | clmul table |  |
| 20 | A | 156 | 0 | 0 | 32 | `verifier::field::clmul` | Table/Field `clmul` | clmul table |  |
| 21 | A | 14 | 0 | 0 | 27 | `verifier::field::reduce` | Table/Field `reduce` | none |  |
| 22 | A | 72 | 0 | 0 | 33 | `verifier::field::clmul_low` | Table/Field `clmulLow` | clmul table |  |
| 23 | D | 67 | 1 | 3 | 545 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | - | - | 24 |
| 24 | D | 60 | 1 | 2 | 371 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | - | - | 26 |
| 25 | A | 61 | 0 | 0 | 30 | `<verifier::field::E as core::ops::arith::Mul>::mul` | Table/Field `eMul` | clmul table |  |
| 26 | D | 30 | 1 | 1 | 108 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | - | - |  |
| 27 | D | 79 | 3 | 1 | 257 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | - | - |  |
| 28 | A | 44 | 1 | 0 | 144 | `verifier::multilinear::dot` | Table/Multilinear `dot` | none |  |
| 29 | D | 51 | 2 | 1 | 143 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | - | - |  |
| 30 | C | 36 | 2 | 1 | 97 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | Spec/Field/ESumBits | - |  |
| 31 | D | 35 | 2 | 1 | 98 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::it...` | - | - |  |
| 32 | D | 69 | 1 | 2 | 428 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::op...` | - | - | 29 |
| 33 | D | 72 | 3 | 1 | 255 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::sl...` | - | - |  |
| 34 | D | 32 | 4 | 1 | 238 | `<verifier::field::E>::sum::<core::iter::adapters::chain::Chain<allo...` | - | - |  |
| 35 | A | 19 | 1 | 0 | 132 | `<verifier::field::E>::sum::<core::iter::adapters::copied::Copied<co...` | Table/Field `eSumCopied` | none |  |
| 36 | A | 196 | 5 | 2 | 496 | `verifier::keccak::linear_transpose::<verifier::field::E> @verifier` | Table/Keccak `linearTranspose` | env; memset (224); Vec<E>::reserve (38); data: pi, rho, magic tables | 38 |
| 37 | C | 56 | 1 | 2 | 304 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier` | TryAllocSpec | - |  |
| 38 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<verifier::field::E>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 39 | A | 11 | 0 | 1 | 58 | `<alloc::raw_vec::RawVecInner<_>>::reserve::do_reserve_and_handle::<...` | Table/Runtime `doReserve` | env; memcpy (223) |  |
| 40 | A | 41 | 0 | 1 | 242 | `<alloc::raw_vec::RawVecInner>::grow_amortized @verifier` | Table/Runtime `growAmortized` | env; memcpy (223) |  |
| 41 | A | 66 | 0 | 1 | 398 | `<alloc::raw_vec::RawVecInner>::finish_grow @verifier` | Table/Runtime `finishGrow` | env; memcpy (223) |  |
| 42 | C | 762 | 16 | 11 | 10740 | `verifier::walk` | Spec/Walk/Execution | - | 58,55,64,69,54,48,53,60,45,59,47,61,44,66 |
| 43 | A | 20 | 0 | 3 | 153 | `<verifier::transcript::Transcript>::new` | Table/Transcript `new` | Sponge::new (213) | 213 |
| 44 | C | 97 | 2 | 4 | 831 | `<verifier::transcript::Transcript>::next_scalars` | Spec/Transcript/NextScalars | - | 38,212 |
| 45 | C | 509 | 11 | 10 | 64 | `verifier::layout::build_layout` | Spec/Layout/BuildLayout | - | 176,178,168,173,183,72,71,181,182,175 |
| 46 | A | 61 | 0 | 0 | 55 | `<verifier::hash::Digest>::from_halves` | Table/Hash `digestFromHalves` | none |  |
| 47 | C | 50 | 0 | 3 | 482 | `verifier::read_ood` | Spec/Whir/Transcript readOodSpec | - |  |
| 48 | C | 949 | 16 | 8 | 12035 | `verifier::bus::verify_bus_balance` | Spec/Bus/VerifyBusBalance | - | 87,159,160,154,38,153,150,155,158,152,161,34,163,146,137,101,85,44 |
| 49 | A | 11 | 0 | 0 | 88 | `<verifier::layout::Table>::n_constraints` | Table/Layout `nConstraints` | data: n_constraints table |  |
| 50 | A | 88 | 0 | 0 | 52 | `verifier::transcript::grinding_bits` | Table/Transcript `grindingBits` | none |  |
| 51 | A | 42 | 0 | 2 | 196 | `<verifier::transcript::Transcript>::grind_check` | Table/Transcript `grindCheck` | none |  |
| 52 | A | 19 | 0 | 2 | 39 | `<verifier::transcript::Sponge>::sample` | Table/Transcript `sample` | none |  |
| 53 | C | 87 | 2 | 2 | 412 | `verifier::field::powers` | Spec/Field/Powers | - |  |
| 54 | C | 517 | 16 | 7 | 156 | `verifier::bus::table_sumcheck` | Spec/Bus/TableSumcheck | - | 58,84,38,146,145,85,44 |
| 55 | C | 49 | 0 | 2 | 179 | `<alloc::vec::Vec<verifier::field::E> as core::clone::Clone>::clone ...` | CloneESpec | - |  |
| 56 | A | 19 | 0 | 1 | 61 | `<verifier::hash::Digest>::halves` | Table/Hash `digestHalves` | memcpy (223) |  |
| 57 | A | 21 | 0 | 0 | 70 | `<verifier::layout::Layout>::committed` | Table/Layout `committed` | none |  |
| 58 | C | 72 | 1 | 3 | 254 | `<verifier::field::E as alloc::vec::spec_from_elem::SpecFromElem>::f...` | FromElemESpec | - | 38 |
| 59 | C | 110 | 1 | 5 | 340 | `verifier::multilinear::multilinear_eval::<verifier::field::K> @veri...` | Spec/Multilinear/MultilinearEvalK | unprovable as stated: the image's copy is specialized to `walk`'s call and takes two `K... | 38 |
| 60 | D | 626 | 24 | 8 | 4306 | `verifier::keccak::verify_keccak` | - | - | 87,38,139,138,137,90,85,44 |
| 61 | C | 77 | 0 | 4 | 714 | `verifier::ring_switch::ring_switch` | Spec/Whir/RingSwitch switchSpec | - | 133,134 |
| 62 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<verifier::bus::ColumnClaim>>::grow_one @ver...` | Table/Runtime `growOne_columnClaim` | env; memcpy (223) |  |
| 63 | A | 11 | 0 | 0 | 40 | `alloc::boxed::box_new_uninit` | Table/Runtime `boxNewUninit` | env |  |
| 64 | D | 55 | 3 | 6 | 776 | `<alloc::vec::Vec<(verifier::StackWeight, verifier::field::E)>>::ext...` | - | - |  |
| 65 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<(verifier::StackWeight, verifier::field::E)...` | Table/Runtime `growOne_stackClaim` | env; memcpy (223) |  |
| 66 | C | 101 | 1 | 8 | 162 | `verifier::verify_stacked_opening` | Spec/Whir/StackedOpening spec | - | 38,53,74 |
| 67 | A | 13 | 0 | 0 | 39 | `<verifier::transcript::Transcript>::finish` | Table/Transcript `finish` | none |  |
| 68 | A | 1 | 0 | 0 | 34 | `core::ptr::drop_glue::<alloc::vec::Vec<(verifier::StackWeight, veri...` | Table/Runtime `dropVecStackClaim` | none |  |
| 69 | C | 21 | 1 | 1 | 118 | `core::ptr::drop_glue::<alloc::vec::Vec<alloc::vec::Vec<verifier::la...` | DropSpec | - |  |
| 70 | A | 23 | 0 | 2 | 86 | `core::ptr::drop_glue::<verifier::layout::Layout> @verifier` | Table/Runtime `dropLayout` | drop Vec<Table> (71), drop Vec<BusBlock> (72) | 72,71 |
| 71 | C | 25 | 1 | 2 | 103 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Table>> @v...` | DropSpec | - | 69 |
| 72 | C | 21 | 1 | 1 | 118 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::BusBlock>>...` | DropSpec | - |  |
| 73 | A | 1 | 0 | 0 | 34 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Form>> @ve...` | Table/Runtime `dropVecForm` | none |  |
| 74 | C | 928 | 15 | 7 | 149 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{cl...` | Spec/Whir/StackedOpening whirSpec | - | 87,84,38,53,90,47,85,78,44,88,75,82,83,80,77,79,76,86 |
| 75 | C | 150 | 2 | 2 | 897 | `verifier::whir::derive_config` | Spec/Whir/DeriveConfig | - |  |
| 76 | C | 80 | 1 | 4 | 503 | `<verifier::whir::Subspace>::new` | Spec/Whir/Subspace newSpec | - | 117,126 |
| 77 | C | 139 | 5 | 3 | 565 | `verifier::whir::sample_queries` | Spec/Whir/Transcript sampleQueriesSpec | - |  |
| 78 | C | 148 | 6 | 6 | 930 | `<verifier::transcript::Transcript>::merkle` | Spec/Transcript/Merkle | - | 119 |
| 79 | C | 96 | 2 | 2 | 396 | `<verifier::whir::Subspace>::at` | Spec/Whir/Subspace atSpec | - |  |
| 80 | C | 35 | 0 | 4 | 82 | `verifier::whir::novel_eval` | Spec/Whir/Subspace evalSpec | - | 18,116 |
| 81 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<verifier::whir::GluedClaim>>::grow_one @ver...` | Table/Runtime `growOne_gluedClaim` | env; memcpy (223) |  |
| 82 | C | 57 | 1 | 3 | 357 | `verifier::whir::ext_row` | Spec/Whir/ExtRow | - | 38 |
| 83 | C | 104 | 3 | 1 | 416 | `verifier::whir::fold_row` | Spec/Whir/FoldRow | - |  |
| 84 | D | 89 | 2 | 3 | 216 | `<core::option::Option<verifier::field::E> as alloc::vec::spec_from_...` | - | - | 115 |
| 85 | C | 116 | 2 | 6 | 145 | `verifier::transcript::sumcheck` | Spec/Transcript/Sumcheck | - | 107 |
| 86 | D | 79 | 1 | 4 | 603 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{cl...` | - | - | 38,82 |
| 87 | D | 70 | 2 | 4 | 686 | `<[&[verifier::field::E]] as alloc::slice::Concat<verifier::field::E...` | - | - | 106 |
| 88 | C | 83 | 1 | 4 | 370 | `verifier::verify_stacked_opening::{closure#1} @verifier` | Spec/Whir/StackedOpening basisSpec | - | 38 |
| 89 | A | 31 | 0 | 5 | 64 | `<verifier::whir::GluedWeight>::evaluate` | Table/Whir `gluedWeightEvaluate` | clmul table; induced_weight (97) | 97 |
| 90 | C | 146 | 4 | 5 | 776 | `verifier::multilinear::multilinear_eval::<verifier::field::E> @veri...` | Spec/Multilinear/MultilinearEvalE | - | 38 |
| 91 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<verifier::field::E>>::grow_one @verifier` | Table/Runtime `growOne_e` | env; memcpy (223) |  |
| 92 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<verifier::whir::FoldRound>>::grow_one @veri...` | Table/Runtime `growOne_foldRound` | env; memcpy (223) |  |
| 93 | A | 9 | 0 | 4 | 157 | `<verifier::multilinear::Scaler>::new` | Table/Multilinear `scalerNew` | Scaled::new (96) | 96 |
| 94 | A | 17 | 0 | 0 | 230 | `<verifier::multilinear::Scaler>::mul` | Table/Multilinear `scalerMul` | none |  |
| 95 | A | 177 | 1 | 0 | 120 | `<verifier::field::Scaled>::mul` | Table/Field `scaledMul` | none |  |
| 96 | C | 222 | 4 | 4 | 492 | `<verifier::field::Scaled>::new` | Spec/Field/Scaled newSpec | - | 58 |
| 97 | C | 115 | 3 | 5 | 525 | `verifier::whir::induced_weight` | Spec/Whir/InducedWeight | - | 79,76 |
| 98 | A | 40 | 1 | 0 | 223 | `verifier::multilinear::eq_eval` | Table/Field `eqEval` | clmul table |  |
| 99 | A | 83 | 1 | 3 | 234 | `<verifier::StackWeight>::evaluate` | Table/Whir `stackWeightEvaluate` | clmul table; ring_weight (103); eq_above (101) | 101 |
| 100 | A | 10 | 0 | 2 | 88 | `<verifier::ring_switch::RingWeight>::evaluate` | Table/Whir `ringWeightEvaluate` | ring_weight (103) | 103 |
| 101 | C | 34 | 0 | 3 | 234 | `<verifier::multilinear::Placement>::eq_above` | Spec/Multilinear/EqAbove | - |  |
| 102 | A | 67 | 1 | 2 | 207 | `verifier::multilinear::selector_point` | Table/Multilinear `selectorPoint` | env; Vec<E>::reserve (38) | 38 |
| 103 | C | 106 | 4 | 2 | 387 | `verifier::ring_switch::ring_weight` | Spec/Whir/RingWeight spec | - |  |
| 104 | A | 36 | 0 | 0 | 33 | `<verifier::field::E>::square` | Table/Field `eSquare` | none |  |
| 105 | A | 54 | 0 | 0 | 27 | `verifier::field::spread` | Table/Field `spread` | none |  |
| 106 | D | 34 | 0 | 3 | 434 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_extend::Sp...` | - | - | 38 |
| 107 | C | 159 | 0 | 5 | 257 | `<verifier::transcript::Transcript>::sumcheck_round_poly` | Spec/Transcript/SumcheckRoundPoly | - | 110,44 |
| 108 | A | 39 | 1 | 0 | 163 | `verifier::multilinear::poly_eval` | Table/Multilinear `polyEval` | none |  |
| 109 | A | 34 | 0 | 2 | 220 | `<verifier::transcript::Transcript>::next_scalar` | Table/Transcript `nextScalar` | none |  |
| 110 | D | 66 | 0 | 4 | 589 | `<[alloc::vec::Vec<verifier::field::E>] as alloc::slice::Concat<veri...` | - | - | 106 |
| 111 | A | 19 | 0 | 0 | 188 | `<verifier::transcript::Transcript>::next` | Table/Transcript `next` | none |  |
| 112 | A | 43 | 0 | 2 | 111 | `<verifier::transcript::Sponge>::absorb` | Table/Transcript `absorb` | none |  |
| 113 | A | 68 | 0 | 2 | 194 | `<verifier::transcript::Sponge>::duplex` | Table/Transcript `duplex` | none | 114 |
| 114 | C | 391 | 2 | 2 | 643 | `verifier::hash::keccak_f` | Spec/Hash/KeccakF | - |  |
| 115 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>>>::reserv...` | ReserveSpec (generic in T) | - |  |
| 116 | C | 108 | 3 | 3 | 730 | `verifier::whir::novel_basis` | Spec/Whir/Subspace basisSpec | - | 117 |
| 117 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<verifier::field::K>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 118 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<verifier::field::K>>::grow_one @verifier` | Table/Runtime `growOne_k` | env; memcpy (223) |  |
| 119 | C | 144 | 2 | 5 | 276 | `<verifier::merkle::MerklePath>::root` | Spec/Merkle/Merkle | - | 120,121 |
| 120 | C | 53 | 0 | 4 | 187 | `verifier::merkle::hash_leaf` | Spec/Merkle/Merkle | - | 124,122 |
| 121 | C | 111 | 0 | 4 | 56 | `verifier::merkle::hash_pair` | Spec/Merkle/Merkle | - | 122 |
| 122 | C | 136 | 1 | 3 | 472 | `verifier::hash::keccak_hash` | Spec/Hash/Keccak | - | 114,123 |
| 123 | C | 430 | 0 | 1 | 40 | `verifier::hash::xor_block` | Spec/Hash/Keccak | - |  |
| 124 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<u8>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 125 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<u64>>::grow_one @verifier` | Table/Runtime `growOne_u64` | env; memcpy (223) |  |
| 126 | C | 165 | 4 | 3 | 933 | `verifier::whir::subspace_roots` | Spec/Whir/Subspace rootsSpec | - | 117 |
| 127 | A | 291 | 0 | 0 | 198 | `<verifier::field::K>::inv` | Table/Field `kInv` | clmul table |  |
| 128 | A | 21 | 0 | 0 | 51 | `verifier::whir::whir_queries` | Table/Whir `whirQueries` | data: WHIR query tables (InData) |  |
| 129 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<usize>>::grow_one @verifier` | Table/Runtime `growOne_usize` | env; memcpy (223) |  |
| 130 | A | 45 | 0 | 5 | 231 | `<verifier::bus::ColumnClaim>::on_stack` | Table/Bus `onStack` | stack_point (131) | 131 |
| 131 | C | 32 | 0 | 5 | 237 | `<verifier::multilinear::Placement>::stack_point` | Spec/Multilinear/StackPoint | - | 87 |
| 132 | A | 68 | 1 | 2 | 456 | `<verifier::transcript::Transcript>::samples` | Table/Transcript `samples` | env; Vec<E>::reserve (38) | 38 |
| 133 | C | 116 | 4 | 3 | 613 | `verifier::ring_switch::ring_coefficients` | Spec/Whir/RingSwitch coefficientsSpec | - | 38 |
| 134 | C | 109 | 2 | 3 | 387 | `verifier::ring_switch::ring_target` | Spec/Whir/RingSwitch targetSpec | - | 38 |
| 135 | A | 46 | 1 | 0 | 179 | `verifier::ring_switch::ring_psi` | Table/Whir `ringPsi` | clmul table |  |
| 136 | A | 13 | 1 | 0 | 58 | `verifier::ring_switch::frobenius_8` | Table/Whir `frobenius8` | none |  |
| 137 | C | 102 | 3 | 5 | 227 | `verifier::multilinear::eq_kernel` | Spec/Multilinear/EqKernel | - | 58 |
| 138 | D | 481 | 4 | 7 | 102 | `verifier::keccak::verify_layer` | - | - | 143,141,142,31,32,27,140,137,85,44 |
| 139 | D | 208 | 3 | 7 | 75 | `verifier::keccak::open` | - | - | 84,137,85 |
| 140 | C | 132 | 2 | 3 | 466 | `verifier::keccak::instance_weights` | Spec/Keccak/InstanceWeights | - | 38,30 |
| 141 | D | 74 | 1 | 3 | 340 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>> as alloc...` | - | - | 115 |
| 142 | D | 110 | 1 | 2 | 288 | `core::array::try_from_fn::<core::ops::try_trait::NeverShortCircuit<...` | - | - |  |
| 143 | D | 106 | 1 | 3 | 405 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_from_iter_...` | - | - | 38 |
| 144 | A | 3 | 0 | 1 | 52 | `<verifier::hash::Digest>::words` | Table/Hash `digestWords` | memcpy (223) |  |
| 145 | D | 11 | 0 | 2 | 99 | `<verifier::layout::Table>::constraints` | - | - | 148 |
| 146 | D | 16 | 0 | 2 | 103 | `<verifier::layout::Form>::evaluate` | - | - | 33 |
| 147 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<verifier::field::E>, alloc...` | Table/Runtime `growOne_vecEVecE` | env; memcpy (223) |  |
| 148 | D | 67 | 0 | 1 | 67 | `verifier::layout::jump_constraints` | - | - |  |
| 149 | A | 21 | 0 | 2 | 42 | `<verifier::transcript::Sponge>::absorb_nonce` | Table/Transcript `absorbNonce` | none |  |
| 150 | D | 147 | 3 | 4 | 981 | `verifier::bus::bus_layout` | - | - | 173,174 |
| 151 | A | 10 | 0 | 0 | 27 | `verifier::bus::bus_grinding_bits` | Table/Bus `busGrindingBits` | none |  |
| 152 | D | 462 | 13 | 7 | 3273 | `verifier::bus::verify_gkr_grand_products` | - | - | 110,141,38,172,171,85 |
| 153 | D | 114 | 4 | 2 | 288 | `<[usize; 2]>::try_map::<core::ops::try_trait::NeverShortCircuit<ver...` | - | - |  |
| 154 | D | 28 | 0 | 2 | 92 | `<alloc::vec::Vec<verifier::bus::ColumnClaim> as core::convert::From...` | - | - |  |
| 155 | D | 52 | 0 | 2 | 90 | `verifier::bus::verify_bus_balance::{closure#0} @verifier` | - | - |  |
| 156 | A | 52 | 1 | 0 | 179 | `verifier::multilinear::index_mle` | Table/Multilinear `indexMle` | none |  |
| 157 | A | 2 | 0 | 0 | 25 | `verifier::layout::gpow` | Table/Layout `gpow` | clmul table (via E::pow) |  |
| 158 | D | 145 | 0 | 1 | 134 | `verifier::bus::verify_bus_balance::{closure#2} @verifier` | - | - |  |
| 159 | D | 188 | 4 | 3 | 444 | `<verifier::layout::Form as alloc::vec::spec_from_elem::SpecFromElem...` | - | - | 169,165 |
| 160 | D | 75 | 1 | 4 | 1886 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_from_e...` | - | - | 168 |
| 161 | C | 72 | 0 | 6 | 467 | `<verifier::bytecode::Bytecode>::evaluate` | Spec/Bytecode/Evaluate | - | 23,137 |
| 162 | A | 14 | 0 | 0 | 68 | `verifier::layout::constant` | Table/Layout `constant` | none |  |
| 163 | D | 177 | 8 | 3 | 2839 | `<verifier::layout::Form>::add_scaled` | - | - | 165 |
| 164 | A | 68 | 1 | 0 | 168 | `verifier::multilinear::padding_weight` | Table/Multilinear `paddingWeight` | none |  |
| 165 | D | 49 | 0 | 2 | 300 | `<alloc::vec::Vec<usize> as core::clone::Clone>::clone @verifier` | - | - |  |
| 166 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<usize>, verifier::field::E...` | Table/Runtime `growOne_vecUsizeE` | env; memcpy (223) |  |
| 167 | A | 35 | 0 | 0 | 274 | `<verifier::layout::Form>::term` | Table/Layout `term` | env |  |
| 168 | D | 142 | 2 | 3 | 1627 | `<alloc::vec::Vec<verifier::layout::Form> as core::clone::Clone>::cl...` | - | - | 165 |
| 169 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<verifier::layout::Form>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 170 | A | 45 | 2 | 0 | 70 | `<verifier::field::E>::pow` | Table/Field `ePow` | clmul table |  |
| 171 | D | 62 | 1 | 5 | 654 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | - | - | 44 |
| 172 | D | 39 | 0 | 6 | 1035 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | - | - | 90 |
| 173 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<usize>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 174 | C | 122 | 6 | 3 | 489 | `verifier::multilinear::stack_offsets` | Spec/Multilinear/StackOffsets | - | 37 |
| 175 | D | 222 | 1 | 9 | 247 | `verifier::layout::tables` | - | - | 58,114,188,190,191,187,189 |
| 176 | D | 73 | 1 | 4 | 1787 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::extend_trusted::<cor...` | - | - | 178,168 |
| 177 | A | 12 | 0 | 0 | 172 | `<verifier::layout::Table>::count_columns` | Table/Layout `countColumns` | data: count_columns table |  |
| 178 | C | 10 | 0 | 2 | 150 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::reserve @verifier` | ReserveSpec (generic in T) | - |  |
| 179 | A | 34 | 0 | 0 | 135 | `verifier::layout::col` | Table/Layout `col` | clmul table (via E::pow) |  |
| 180 | A | 7 | 0 | 0 | 37 | `verifier::layout::keccak_shape` | Table/Layout `keccakShape` | none |  |
| 181 | D | 159 | 2 | 3 | 1017 | `verifier::layout::column_kappas` | - | - | 37,173 |
| 182 | D | 126 | 2 | 4 | 781 | `verifier::layout::stack` | - | - | 37,173,186,174 |
| 183 | D | 78 | 0 | 1 | 128 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | - | - |  |
| 184 | A | 12 | 0 | 0 | 27 | `verifier::layout::qkeccak_slot` | Table/Layout `qkeccakSlot` | none |  |
| 185 | A | 3 | 0 | 0 | 25 | `verifier::layout::is_output_lane` | Table/Layout `isOutputLane` | none |  |
| 186 | D | 90 | 5 | 3 | 627 | `verifier::layout::stacked_blocks` | - | - | 173 |
| 187 | D | 370 | 7 | 7 | 2122 | `verifier::layout::flushes_keccak` | - | - | 169,195,197,210,205,208,209 |
| 188 | D | 261 | 0 | 8 | 1623 | `verifier::layout::flushes_arith` | - | - | 195,197,196,205,193,207 |
| 189 | D | 111 | 0 | 8 | 920 | `verifier::layout::flushes_set` | - | - | 195,196,205 |
| 190 | D | 223 | 0 | 8 | 1461 | `verifier::layout::flushes_deref` | - | - | 195,197,196,205,204,203 |
| 191 | D | 199 | 0 | 8 | 1537 | `verifier::layout::flushes_jump` | - | - | 195,196,194,193 |
| 192 | A | 43 | 0 | 0 | 269 | `verifier::layout::prod` | Table/Layout `prod` | clmul table (via E::pow) |  |
| 193 | D | 25 | 0 | 4 | 234 | `<verifier::layout::Form as core::ops::arith::Add>::add` | - | - | 163 |
| 194 | D | 82 | 0 | 3 | 1507 | `<verifier::layout::Flushes>::state_derived` | - | - | 200 |
| 195 | D | 117 | 0 | 6 | 2922 | `<verifier::layout::Flushes>::bytecode` | - | - | 202,198 |
| 196 | D | 85 | 0 | 7 | 2029 | `<verifier::layout::Flushes>::memory_cols` | - | - | 197 |
| 197 | D | 41 | 0 | 6 | 1264 | `<verifier::layout::Flushes>::memory` | - | - | 198 |
| 198 | D | 65 | 0 | 5 | 1819 | `<verifier::layout::Flushes>::counted` | - | - | 199,200 |
| 199 | D | 80 | 0 | 4 | 817 | `<[&[verifier::layout::Form]] as alloc::slice::Concat<verifier::layo...` | - | - | 202 |
| 200 | D | 54 | 0 | 2 | 1188 | `<verifier::layout::Flushes>::pair` | - | - |  |
| 201 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<alloc::vec::Vec<verifier::layout::Form>>>::...` | Table/Runtime `growOne_vecForm` | env; memcpy (223) |  |
| 202 | D | 127 | 2 | 3 | 1173 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_extend...` | - | - | 169,165 |
| 203 | D | 146 | 2 | 5 | 1409 | `<verifier::layout::Form>::sum::<core::iter::adapters::chain::Chain<...` | - | - | 206,193 |
| 204 | D | 63 | 0 | 5 | 987 | `<verifier::layout::Form>::sum::<[verifier::layout::Form; 3]> @verifier` | - | - | 193 |
| 205 | D | 23 | 0 | 4 | 1801 | `<verifier::layout::Flushes>::state_step` | - | - | 194 |
| 206 | D | 1 | 0 | 1 | 34 | `<[core::mem::maybe_uninit::MaybeUninit<verifier::layout::Form>] as ...` | - | - |  |
| 207 | D | 84 | 1 | 5 | 1533 | `<verifier::layout::Form>::sum::<core::iter::adapters::map::Map<core...` | - | - | 193 |
| 208 | D | 59 | 3 | 1 | 112 | `verifier::layout::keccak_cell_lanes` | - | - |  |
| 209 | D | 117 | 0 | 6 | 1666 | `verifier::layout::layout_limb` | - | - | 211 |
| 210 | D | 68 | 0 | 6 | 1821 | `<verifier::layout::Flushes>::memory_if` | - | - | 198,193 |
| 211 | D | 70 | 3 | 5 | 1158 | `<verifier::layout::Form>::sum::<core::iter::adapters::flatten::Flat...` | - | - | 193 |
| 212 | C | 35 | 0 | 3 | 451 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<...` | Spec/Transcript/ScalarsIter | - |  |
| 213 | C | 37 | 0 | 3 | 176 | `<verifier::transcript::Sponge>::new` | Spec/Transcript/SpongeNew | - | 114 |
| 214 | A | 2 | 0 | 11 | 48 | `verifier::verify_execution` | Table/Walk `verifyExecution` | walk (42) | 42 |
| 215 | C | 147 | 2 | 5 | 892 | `<verifier::bytecode::Bytecode>::new` | Spec/Bytecode/New | - | 124,217,122 |
| 216 | A | 287 | 2 | 0 | 164 | `verifier::bytecode::is_valid_encoding_of_a_leanisa_program` | Table/Bytecode `isValidEncoding` | none |  |
| 217 | D | 123 | 2 | 4 | 729 | `verifier::bytecode::block_members` | - | - | 173,219,218 |
| 218 | D | 193 | 7 | 3 | 1609 | `verifier::bytecode::group_by_word` | - | - | 220 |
| 219 | C | 130 | 3 | 3 | 621 | `verifier::bytecode::counting_sort::<usize, verifier::bytecode::bloc...` | Spec/Bytecode/CountingSortUsize; partial proof: two loops (Proof/Bytec | - | 37 |
| 220 | D | 105 | 3 | 2 | 558 | `verifier::bytecode::counting_sort::<(u64, u16), verifier::bytecode:...` | - | - |  |
| 221 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<(verifier::field::K, alloc::vec::Vec<u16>)>...` | Table/Runtime `growOne_kVecU16` | env; memcpy (223) |  |
| 222 | A | 15 | 0 | 1 | 191 | `<alloc::raw_vec::RawVec<u16>>::grow_one @verifier` | Table/Runtime `growOne_u16` | env; memcpy (223) |  |
| 223 | C | 127 | 10 | 1 | 819 | `compiler_builtins::mem::memcpy` | MemcpySpec | - |  |
| 224 | C | 38 | 3 | 1 | 603 | `compiler_builtins::mem::memset` | MemsetSpec | - |  |
| 225 | C | 268 | 20 | 1 | 2116 | `compiler_builtins::mem::memmove` | MemmoveSpec | - |  |
| 226 | A | 12 | 1 | 0 | 77 | `memcmp` | Table/Runtime `memcmp` | none |  |
| 227 | A | 2 | 0 | 1 | 40 | `memcpy` | Table/Runtime `memcpy` | memcpy (223) | 223 |
| 228 | A | 2 | 0 | 1 | 40 | `memmove` | Table/Runtime `memmove` | memmove (225) | 225 |
| 229 | A | 2 | 0 | 1 | 603 | `memset` | Table/Runtime `memset` | memset (224) | 224 |
