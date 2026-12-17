# Formalizing the wrapper guest in Lean: design

Scope: `doc/zk/recursion/paper/40-guest.md` (Def 4.6, 4.7, 4.8, Lemma 4.10, Prop 4.11, Thm 4.13, 4.17, 4.19, Def 4.20, section 4.6 T1 to T12), `00-main.md` Theorem 1 items 3 and 4. Repository paths are relative to `formal/` unless they start with `doc/` or `guests/`.

Items marked **[unchecked]** were not checked against the code for lack of time.

## 0. Three facts that decide the design

1. **The program is a family indexed by `s`, so it can never be a kernel literal.** `LeanIsaProgram.instructions : Fin (2^logSize) → LeanIsaInstruction` (`Spec/LeanIsa.lean:183`) is a function. Every theorem is "for all supported `s`", so the KernelLit certificate pattern (`Proofs/lean_vm/LeanVM/Guest/KernelLit.lean`), which checks one fixed compiled program, does not apply. Every property must be proved parametrically in `s`, and the kernel never evaluates the 7,481,344 slots.
2. **A `VerifierProgram` cannot be lowered by a verified compiler.** Its continuations (`read (k : E → …)`, `Spec/Verifier/Transcript.lean:111`) and every check between messages are opaque Lean functions on concrete `E` (`require (c : Prop)`). GAP 3's "compile from the Lean `VerifierProgram`" can only mean one of two things. (a) A staged reimplementation of each phase over symbolic cells, with a refinement proof against the Spec phase (recommended). (b) Rewriting the trusted Spec verifier as a deep or generic embedding. Option (b) changes the trusted statement that the 476k-line guest proof and all protocol proofs unfold. It is rejected: it lowers the quality of the statement and costs a re-proof of everything.
3. **Global facts about the whole program can be checked at generation time instead of proved.** Define `wrapperProgram s := let b := build s; if validate b then some b.program else none`. `build` is untrusted compiled Lean code with no proofs. `validate` is a `Bool` checker with one soundness theorem proved for any input. "Supported" is `wrapperProgram s ≠ none`, which has the same nature as Def 4.4 ("Compile(s) completes and fits"). Compiled code runs `validate` when generating; the kernel never does. So the dummy work's 7.3M slots (placement, allocator, interleaving, counts) need no structural proof, and GAP 1 (faithfulness of the Rust lowering) disappears. Only the child check's rows need a semantic proof.

## 1. Options for defining the program

| Option | Reused | New obligations | Cost at 7.5M | Verdict |
| --- | --- | --- | --- | --- |
| A. Lean generator mirroring the Rust prototype (symbolic `E` and builder, `field.rs`, `emit.rs`, `wide.rs`) | prototype logic, path lemmas | Rust lowering faithful (GAP 1), and every dummy fact proved structurally | structural proofs of an imperative allocator over 3L cells are heavy | only as the untrusted `build`, behind `validate` |
| B. Verified lowering of `VerifierProgram` | Spec verifier | impossible as stated (fact 2) unless the Spec is rewritten | n/a | rejected |
| C. zkDSL plus the existing Lean front end and pack proofs (`Guest/Source.lean`, `Expand.lean`) | compiler front end, certificate families | per-program kernel certificates for each `s`; no ∀ s theorem; calls and heap emit DEREF and taken JUMP | about 190k child instructions per statement through the certificate pipeline | rejected |
| D. Hybrid: existing compiled `verify_sub` plus a dummy generator | `GuestSoundness` | breaks privacy (section 3) | n/a | rejected |
| **E. Recommended**: staged child walk in Lean (a small IR over cells, one refinement lemma per Spec phase) + untrusted builder for placement and dummy work + `validate` with generic soundness | path lemmas, typed runs, sponge correspondence, hash and algebra lemmas, `witness?_spec` | phase refinements (the real work), gadget lemmas, validator soundness | kernel evaluates only small numeric facts | **recommended** |

Under E, the Lean generator is the reference. The deployed program comes from `lake exe wrapper-gen` (or the Rust prototype is made to reproduce it, checked by digest). The Rust witness code (`opening.rs::witness`) stays the prover's side, since the advice order follows the proof's read order.

Clean (`.lake/packages/Clean`, already a dependency through `Protocol/ToClean`) would be an alternative IR: a `Circuit` monad over a `FiniteField`, with soundness and completeness per gadget. It witnesses intermediates, which roughly doubles the XOR and MUL rows without a peephole pass, and its automation targets small prime-field circuits. A thin custom IR whose gadgets are exactly `field.rs`'s is simpler. **[unchecked: E's `FiniteField` instance for Clean]**

## 2. Stage list (dependency order; each stage is one agent, hours to a day or two, no `sorry`)

Namespace `LeanVM.Privacy.Wrapper`, directory `Proofs/lean_vm/LeanVM/Privacy/Wrapper/`.

- **S0 `Constants`**: `M, L, PRIVATE, ALIGNED, ZERO, ONE, ROWS, N := 7481344`. Lemma `buildLayout_congr_length` (`buildLayout` reads the bytecode only through its length, `Spec/Verifier/Layout.lean:801`), then `decide +kernel`: log memory 27 gives `stackLog = 30`, `stackLanes = 61` and the committed size. [Prop 4.11, T2]
- **S1 `Sym`**: `Sym := const E | cell ℕ`, `Gen` state (next cell, rows with hints, memo, literals), monad `GenM := StateT Gen (Except String)`. Gadgets `add mul equal nonzero boolean inK bits limbs advice` with constant folding and memo. `⟦·⟧ₘ`, and `RowHolds m` via Spec `executeWith` (`Spec/LeanIsa.lean:318`) at fp = 1. Invariant `Gen.Ok`; a soundness and a completeness lemma per gadget. [Def 4.2]
- **S2 `Perm`**: the `perm` gadget (KECCAK `state`, even layout, MUL-ONE copies). Output cells are `cellsOfState (keccakF1600 (stateOfCells in false))`, and limb 2 = 0 is forced. Reuse `Guest/Value/KeccakChain.lean` (`KeccakHolds.out_plain`, `out_block`) and `B1/Common/Sponge.lean` `permOf`. [gadget 8]
- **S3 `Transcript`**: 13 sponge cells, `absorbScalar`, `absorbDigest`, `duplex`, `challenge`, `grind` (17 low bits of lane 3). Refinement to Spec `absorb`, `squeeze`, `absorbNonce` through `Fs`/`Fs.Carries` (`B1/Common/Sponge.lean:169,207`) and `scalarCells`/`rateCell` (`Guest/Value/KeccakDuplex.lean:47,53`). [Def 4.3.4; Thm 4.19 step 1; Lemma 4.14 b to e]
- **S4 `Network`**: the bitonic `network n : Network` (`Privacy/PathRouting.lean:21`). Soundness from `route_perm`/`route_map` (`:29,:41`) and `switch_eq` (`PathGates.lean:27`). Completeness needs the bitonic sorter to sort (0-1 principle), which is new. [GAP 3(c)]
- **S5 `Queries`**: `bits(·,192)` windows, sentinel padding, routing, tail checks, `bits(·,d)`. Premises of `route_unpad` (`PathRouting.lean:65`). Agreement with Spec `sampleQueriesAux` (`Spec/Verifier/Whir.lean:48`). [Def 4.3.5]
- **S6 `HashRow`**: `hash_row` is `keccak256` of the leaf bytes (multi-block), and `hash_pair` is `hashPair`. Reuse `cellsBytes_digestScalars` and `hashesPair_digests` (`B1/Merkle/Climb.lean:37,61`). [GAP 3(b)]
- **S7 `Merkle`**: full paths and duplicate gates. Soundness: `Gates` → `Adjacent` (`gates_iff`, `PathGates.lean:112`), → `Checked` (`Paths.lean:33`), → `Routed` (`PathReplay.lean:25`). Completeness: `checked_of_openWithHash` and `openWith_iff` (`Pruning.lean:155,191`), and `batch_eq` (`PathRouting.lean:106`) for routed λ powers. Relates to `openPhaseWithHash` (`B1/Common/Typed.lean:84`). [Def 4.3.6; Thm 4.19 step 2]
- **S8 `Walk/*`**: one module per phase. Each has `sound` (rows hold ⇒ `runTyped` of the Spec phase succeeds, sponge carried, stream consumed) and `complete`. Use the normal forms of `Protocol/Verifier/Phases.lean` where they exist; the bus, tables and Keccak phases have none yet, so add them first.
  - a: announcement, commit, OOD (`Lib.lean:27,42`, `Whir.lean:208`)
  - b: bus GKR (`Bus.lean:75 to 216`)
  - c: table sumcheck (`Bus.lean:240`, `Lib.lean:49`)
  - d: public input (`Lib.lean:67`)
  - e: Keccak claims and reduction, with factored weights (`Keccak.lean:103 to 201`; reuse `B1/KeccakGkr/KFormMath.lean`, `Protocol/Keccak/Linear.lean`)
  - f: ring switch (`RingSwitch.lean:55`)
  - g: stacked WHIR (`Whir.lean:145 to 226`; reuse `Protocol/Whir/Sound/Novel.lean` `novelEval_eq`, `Protocol/Whir/Complete/Levels.lean`, `B1/Opening/FoldAlg.lean`)
  - h: bytecode evaluation (`Lib.lean:139`, public words, constants folded)

  These run in parallel after S1 to S3, S5 and S7.
- **S9 `Walk`**: `childCheck s`; `childCheck_sound : RowsHold m rows → Replays s (xsOf m) (osOf m) ∧ (∀ ph ∈ osOf m, Routed keccak256 ph) ∧ (xsOf m).take 8 = σ`, the premises of `accepts_of_replay` (`Privacy/ChildPaths.lean:75,85`); `childCheck_complete`; no DEREF; every JUMP has `oc = ZERO`. [Thm 4.19 steps 1 to 4; Lemma 4.14; GAP 3(d)]
- **S10 `Streams`**: `W(w)` from the byte run (`B1/Common/Bytes.lean`: a run on bytes is a typed run on what it records), full paths, honest switch bits, and `honestFill`. [Def 4.7.1]
- **S11 `Build`** (untrusted, no proofs): a Lean port of `plan.rs`, `plan/joint.rs`, `doc/zk/recursion/protocol/src/list.rs` (as generated data), `memory.rs`, `pad.rs::positions` and `wide.rs::place`. It outputs the program, cell kinds, child slots, sites, order pairs and coin layout. `lake exe wrapper-gen` writes the program and its digest. [Def 4.6]
- **S12 `Validate`**: the checks are
  - V1: JUMPs before slot N−1 have `oc = 2`, the halt JUMP, `SET 2 0` and `SET 4 1`;
  - V2: the child slots hold `relocate (childCheck s).rows`, in order;
  - V3: write-once dummy outputs, dummy inputs of defined kind, no dummy write to a child cell, KECCAK flags `state`/`two` with zero slots, DEREF patterns (fixed pointer or order pair);
  - V4: counts equal `ROWS`;
  - V5: the k-th KECCAK is a child row iff `k ∈ [1077248, 1077248+n₅)`, plus the interface facts of S17.

  Generic soundness theorems, plus `wrapperProgram`.
- **S13 `Control`**: Lemma 4.10 from V1, at any memory size (registers `(g^i, 1)`, every slot `< N` holds, `addressOfIndex` injective), and `opcodeCount = ROWS`. [Lemma 4.10, Prop 4.11]
- **S14 `Execute`**: the coin type `R` (switch bits, order bits, `Fin 2^27 → E` with limbs masked by kind). `execute w r` is a fold: child honest fill, then kinds and coins, then dummy producers in slot order, then DEREF copies last, since an order read can precede its target's writer. `complete : s.Accepts w → ValidExecution`, and `fixedShape` through `witness?_spec` (`Prover/Witness.lean:1778`). [Thm 4.17, 4.13; GAP 2]
- **S15 `Decode`**: reads the relocated stream cells, with an explicit byte encoder. Add `PathReplay.encode` and make the existential suffix of `PathReplay.decode` (`PathReplay.lean:86`) a function. `extracts : Wrapper.Extracts g decode` (`Extracts.lean:39`). [Thm 4.19, Def 4.20, Thm 1 item 4]
- **S16 `Wrapper`**: `wrapperOf s h keep : Wrapper s R` (`Experiment.lean:39`), `Wrapper.Uniform` (`Extracts.lean:93`), `FixedShape` (`Experiment.lean:50`), composition with `Extracts.sound`. [Thm 1 item 3]
- **S17 `Interface`**: `cellClass s : Fin 2^27 → {const v, child, coin j, derived}`. Split lemma: child cells are functions of `W(w)`, coin cells of `r` (T8, T9). Public registers and the KECCAK zero columns (T1), sites and the private interval (T3), Fresh and Switch input laws (T4, T5), order pairs (T6), uniform cells (T7), cells never accessed (T10), T11 by construction, T12 from S14. Proofs come from V3 and V5. [4.6] **[unchecked: the exact premises the algebra modules (`Coordinates`, `PackTrace`, …) need]**
- **S18 non-vacuity and conformance** (CI, not a proof): `wrapper-gen` on the stack-16 test children gives `isSome`, the Rust digest matches, and the Rust executor accepts the image.

## 3. Reusing the existing recursion guest

Its compiled code cannot be the child check. The privacy proof needs four things of the child check's trace:

- P1: pc, fp, opcode and operands of every row are functions of `s` (Lemma 4.10, 4.12.1, T1);
- P2: `DEREF.ptr` is public except on order pairs, and `n₃ = 0` (T6, Def 4.4);
- P3: the child's KECCAK calls fill a fixed interval of fixed length `n₅`, in order (T3);
- P4: child values only in `[PRIVATE, ALIGNED)` (T8).

`guests/lean_ethereum.py` breaks each one:

- table lookups at child-derived pointers (`query_window` → `tabs[w]` :862, `assert_small_g_power` → `shares[d]` :795) break P2;
- data-dependent branches (`if flags[...] != 0` in `verify_merkle_cap` :1173, `if g_log != GEN**floor` :813) break P1;
- flagged cap nodes are hashed only when reached, so the KECCAK count depends on the queries (breaks P3);
- calls and frames emit DEREF and taken JUMP rows (breaks P2, and Lemma 4.10's proof).

Two further mismatches:

- `verify_sub` defers the bytecode claim and verifies proofs of the guest itself: `ChildrenProven` uses `verifyDeferred` with the guest's own bytecode and IV (`Security/GuestSoundness.lean`), with `kbc` fixed to the guest's size.
- Accommodating it would mean redoing sections 32 and 35 (all DEREF rows dummy), plus a privacy-shaped rewrite of `verify_sub` with new B1 proofs, on the order of 100k lines by analogy with `B1/Whir` (33k), `B1/Opening` (14k) and `B1/VerifySub` (17k).

What carries over (lemmas, not code):

- typed runs: `runTyped`, `openPhaseWithHash` (`B1/Common/Typed.lean:84,95`), `B1/Common/Bytes.lean`;
- sponge correspondence: `B1/Common/Sponge.lean`, `Guest/Value/KeccakDuplex.lean`, `KeccakChain.lean`;
- hash lemmas: `B1/Merkle/Climb.lean`;
- algebra of the factored forms: `B1/KeccakGkr/KFormMath.lean`, `B1/Opening/NovelEval.lean`, `FoldAlg.lean`, `Protocol/Whir/*`;
- phase normal forms: `Protocol/Verifier/Phases.lean`;
- `witness?_spec` and `isSome_witness?_iff` (`Prover/Witness.lean:1778,1786`);
- all of `Privacy/{Paths,PathGates,PathRouting,PathReplay,Pruning,ChildPaths}`.

## 4. Risks and fallbacks

1. **The phase refinements (S8b, c, e, g) dominate, and three phases lack normal forms.** Fallback: one generic sumcheck and GKR-layer refinement lemma reused across phases. Write the staged walk to follow the Lean Spec, not the Rust code, to keep the refinements near line by line.
2. **The instruction budget.** A walk that follows the Lean Spec may exceed 4096 KECCAK or 130816 XOR rows, or the free MUL rows. It must keep the prototype's optimizations (factored Keccak weights, memo, constant folding), and each one costs an algebraic lemma. Its counts `n(s)` differ from the Rust ones, so Prop 4.5 and the algebra scripts' placement facts must be recomputed on the Lean output, or the Rust lowering made to follow the Lean one.
3. **Bitonic sorting completeness (S4).** Fallback: a named `Prop` `BitonicSorts n` as an explicit hypothesis of completeness only (soundness does not need it), or a simpler network if the MUL budget allows.

Also: vacuity of "supported" is shown only by compiled code (S18). `wrapperProgram`, `build` and `execute` must be irreducible after their spec lemmas, with large numerals generalized (`AGENTS.md`, "Build time"). The interface may not match the algebra layer's hypotheses until they are connected.

## 5. Size

About 2,300 lines of staged walk, 2,500 of untrusted builder, 600 of validator, and 30k to 35k of proofs: about 40k lines in total. About 50 agent-days, or 55 to 65 with review and repair. After S1 to S3, five to six agents in parallel take about 3 to 4 weeks of wall time.

Per-stage estimates (agent-days): S0 0.5, S1 1.5, S2 1, S3 2, S4 2.5, S5 1.5, S6 2, S7 2.5, S8 about 17 (b 3, c 3, e 4, g 4 to 5, the rest 3), S9 2, S10 1.5, S11 3, S12 3, S13 1.5, S14 2.5, S15 1.5, S16 0.5, S17 3, S18 1.

**[unchecked]** Per-phase line counts are estimates, not measured against the modules.
