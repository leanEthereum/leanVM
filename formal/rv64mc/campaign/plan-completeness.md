# Completeness: what is left after C0

Batch C0 (`formal/rv64mc-complete-c0`) added `CompleteVerdict` to `EndStatement.lean` (the user's option (a), `scope-completeness.md`), and reduced it to one pure Model statement: `rv64_completeVerdict_of : ModelComplete → CompleteVerdict image` (`Final/Complete.lean`). The machine side is done: `mainWRT_image` (`Final/MainSpecWRProof.lean`) already gives `a0 = 0 ↔ MainW.MainAcc words` on every decodable input under `2^16` words, so no new machine-code contract is needed. What is left is `ModelComplete`:

```lean
def ModelComplete : Prop :=
  ∀ (program : LeanIsaProgram) (publicInput : Digest) (proof : Proof),
    (∀ phase ∈ proof.openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64) →
    verify (bytecodeWords program) publicInput proof = true →
    Model.mainVerdictRust ((bytecodeWords program).map BF64.toBitVec) (Model.digestBits publicInput) proof = true
```

`Model.mainVerdictRust_bytecodeWords` (`Model/Complete.lean`) reduces it to `(verifyExecutionRust bc …).isSome` on a `BytecodeOk` bytecode of fewer than `2^64` words. The survey in C0's defence found no check of the Rust Model that the statement's run does not imply: every remaining step is a `Comp` proof, no statement is false.

## The tool

`Comp m P` (`Model/Transcript.lean`): from a transcript with `TState.Inv`, wherever `runK P` returns, `m.run` returns. `Comp.bind hm hs hk` composes it with the step's existing `SimR` (which lines up the intermediate states and values). Done before C0: the transcript primitives, `Comp.verifyGkr`, `Comp.verifyBusBalance`, `Comp.tableSumcheck`, `Comp.sampleQueries`, `Comp.foldRound`, `Comp.readOod`, `Comp.verifyLayer`. C0 added `Comp.fail_left`, `Comp.ofOption_liftOption_bind` and `Comp.announced` (step 1).

A Rust-only failure point is one of: a `TM.ofOption` the statement has no counterpart of, a `TM.require` proved by `SimR.require_left`, or a pure helper whose `SimR` uses a `_some` lemma (`eqEvalRust_some`, `dotRust_some`, `multilinearEvalRust_some`, `foldRowRust_some`, `novelEvalRust_some`, `inducedWeightRust_some`, `RingWeightRust.evaluate_some`, `terminalWeightRust_some`). Each needs its success lemma (`…_eq`, several exist) and the length fact that discharges it.

## Batch C1: what the tracks share, frozen first

The tracks below run in parallel only if every fact one produces and another consumes is stated before they start. C1 is one module, `Model/Complete/Invariant.lean` (importing `Model.Walk`), that states all of them and proves the few that are shared lemmas; the per-step `Returns` facts are stated there as the tracks' goals (definitions of the target predicates, and the theorem statements in this plan), not proved. Nothing in C1 is a `Comp` proof.

1. **`ClaimSized`**, the length equation alone (the bound on the stack is a layout fact, item 2):

   ```lean
   /-- A column claim the stack can evaluate: its point has its placement's variables. -/
   def ClaimSized (l : LayoutRust) (c : ColumnClaim) : Prop :=
     ∀ p, l.placements.getD c.column none = some p → c.point.length = p.variableCount
   ```

2. **The stack bound, proved once in C1**: `stackOffsets_size_le : ∀ x ∈ sizes, x ≤ (stackOffsets sizes).2` (each `2^size ≤` the sum, so `size ≤ log2Ceil` of it; no lemma in `Model/` gives a size below the stack's log today: `stackRust_spec` only equates `stackRust` with `placementsOf`, `log2Ceil_le` and `stackOffsets_le` bound from above). Its three uses, also proved in C1:
   * `placements_le_stackLog : buildLayoutRust … = some l → ∀ p ∈ l.placements, p.variableCount ≤ l.stackLog` (block columns directly; a `q_keccak` slot column has the `KECCAK` height `h ≤ h + 6`, `qkeccak`'s variables);
   * `logBytecode_le_pushDepth` and `logMemory_le_pushDepth`: `l.logBytecode`, `l.logMemory ≤ (busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth` (the framework sizes are among the push sizes). The first is `Comp.verifyBusBalance`'s `hdepth` (step 3), the second `ClaimSized` of the bus's memory claims (track A).
3. **The `evaluations` shape** (track A produces, track B and A's own table claims consume): `EvalShaped l evs`: `evs.length = 6` and entry `t` is `(pt.take h_t, values)` with `(pt.take h_t).length = h_t` (`h_t = l.tableLogHeights[t]`, `pt` the table sumcheck's point of `max heights` coordinates) and `values.length = (tablesRust[t]).width`. `values.length = width` matters for `ClaimSized`: a longer row would index the next table's block. Today nothing exports it (`Sim.tablePhase`, `SimR.tableSumcheck` are plain equalities, `tableWeights_length` is private, `Model/Bus.lean:1013`).
4. **The ring point's length** (B produces, C consumes): `RingSized l point : ∀ p, l.committed 4 = some p → point.length = p.variableCount` (of the ring point, `openings.inputs.1`, which becomes the ring weight's point) (`4 + (h - 4) + 6`, from `KeccakSized`'s `|claim.point| = h - 4 + 1`). `SimR.verifyKeccak`'s post (`a.toSpec = b`) carries no length, so B states a new `Returns` of it.
5. **The out-of-domain point's length** `= stackLog` (exists: `SimR.readOod`'s post), listed so that C's two-sided relation covers all three weight kinds (`Eq` of a column claim, `Eq` of the ood point, `PlacedRing`).
6. **The form each track delivers.** `Comp.bind` passes downstream only what the step's `SimR` relation says, so each step's facts are a `Returns` joined by `SimR.and_returns`. The statements C1 fixes:
   * `Returns (verifyBusBalanceRust l bc) fun bus ↦ (∀ c ∈ bus.claims, ClaimSized l c) ∧ bus.totals.length = 3 ∧ bus.forms.length = 6 ∧ ∀ f ∈ bus.forms, f.length = 3` (the forms start as `replicate 6 (replicate 3 {})` and are only `modify`-ed; the last two are `Comp.tableSumcheck`'s `hfl`, `hrow`);
   * `Returns (tablePhaseRust l bus) (EvalShaped l)`;
   * `Returns (publicInputRust l pi) fun cs ↦ ∀ c ∈ cs, ClaimSized l c`;
   * `Returns (keccakPhaseRust l evs) fun r ↦ (∀ c ∈ r.1.toSpec.1, ClaimSized l c) ∧ RingSized l r.1.inputs.1` (item 4).
7. **Two-sided stacked claims**: `StackClaimComp stackLog c c'`: `StackClaimRel` and, at every `x` of length `stackLog`, `c.1.evaluate x = some (c'.1 x)`; its three constructors' statements (from `ClaimSized` with `placements_le_stackLog`, from the ood point, from `RingSized`), and the same for glued claims (`GluedComp`: evaluates at every point of its level's `mu` coordinates).
8. **`CompRoots`** and its combinators, before track D is written against hypotheses: `CompRoots pre m P` (`Comp` from transcripts whose ghost roots satisfy `pre`, as `SimRoots`), `CompRoots.bind` with a `SimRoots` step, `CompRoots.bindR` over a `NoCommit` step that keeps the roots, `Comp.toRoots`. Proved in C1 (they are a few lines each, like their `SimRoots` counterparts).

## The steps, in `walkBodyRust`'s order

| step | `Comp` to prove | rests on | Rust-only points to discharge | size |
| --- | --- | --- | --- | --- |
| 1 announced | `Comp.announced` | `buildLayoutRust_spec` | none: an equality | **done (C0)** |
| 2 commit, ood | `Comp.commit` (`TM.commit` vs `commitStack`: the statement's ladder `some`, the shapes `stackShape`'s), then `Comp.readOod` (done) | `commit_succeeds`, `deriveConfigRust_eq` | none | 40 to 80 |
| 3 bus | discharge `Comp.verifyBusBalance`'s hypotheses from `AnnouncedOk`; the bus's `Returns` (C1, item 6) | `buildLayoutRust_bounds`; `hbw` from `log2Strict`; `hdepth` is C1's `logBytecode_le_pushDepth` | `evaluateRust` (inside, done), `pushLayout.depth < 64` (the statement's too) | 60 to 120 |
| 4 table phase | `Comp.tablePhase`, and `Returns … (EvalShaped l)` (C1, item 3) | `Comp.grindCheck`, `Comp.sample`, `Comp.tableSumcheck` (done), whose hypotheses are `hh` (six heights), `hf`, `hfl`, `hrow : ∀ f ∈ busForms, f.length = 3` (the bus's `Returns`), `hcp : constraintPowers.length = 2` and `hfp : formPowers.length = 3` (`take 2` and `drop 2` of five powers) | `dotRust (xiPowers.drop n) bus.totals`: lengths `3 = 3` (the bus's `Returns`) | 60 to 100 |
| 5 public input | `Comp.publicInput` | `Comp.sample` | `committed 0 = some` with `0 < variableCount` (`= logMemory ≥ 1`); two `multilinearEvalRust` of 2 values at 1 point | 40 to 70 |
| 6 Keccak | `Comp.verifyKeccak`, `Comp.open`, the layers' `foldlM`, `Comp.keccakPhase` | `Comp.verifyLayer` (done), `KeccakSized` | `evaluations[5]?` (6 tables), `keccakOut + 25 ≤ width` (`40 + 25 ≤ 92`), `verify_keccak`'s shape `require` (`inst.length = logSteps`: the table point is `point.take height`; `4 ≤ logSteps`: floor `9`), `dotRust (lanes.take 25) output`, `atLocalRust`, `linearTransposeRust` (`lt_some`), final `multilinearEvalRust claim.mu low` (`16 = 2^4`) and `dotRust row slices` (`64 = 64`) | 250 to 450 |
| 7a ring switch | `Comp.ringSwitch` | grind, samples | none | 20 |
| 7b stacked opening | `Comp.whirLevels`, `Comp.verifyWhir`, `Comp.verifyStackedOpening` (over C1's `CompRoots`) | `merkle_succeeds`, `finalChecksRust_eq`, `batchedRust_eq`, `SubspaceRust.new_eq`, `LadderFacts`, C1's `StackClaimComp`, `GluedComp`, `placements_le_stackLog`; a new `decide +kernel` over the window (beside `ladderFactsB_window`): at the final level `fold ≤ 2^mu`, tight at `mu = 2`, `fold = 4` for `logN ∈ {16, 20, 24, 28}`, which `finalChecksRust_eq`'s `folded.length ≤ 2^(mu+1)` needs and `LadderFacts` lacks | `TM.merkle`'s `log2_strict` and position check (`leafIndex < 2^64`, `TState.Inv`); `foldRowRust` (one value: the leaf width the Merkle check fixes); `novelEvalRust` at the final level (`2^mu + fold ≤ 2^(mu+1)`: the final level has `mu ∈ 2..5` and folds `4`, the new `decide`); the basis closure and glued weights at the terminal point (length `logN`: `alphas ++ tail`) | 400 to 800 |
| 8 assembly | `Comp.walkBody`, `Comp.walk` (with `finish_succeeds` from `runProof`'s emptiness), the converse of `runProof_of_simRoots`, then `ModelComplete` from `mainVerdictRust_bytecodeWords` and `TState.inv_new` | all of the above, `SimRoots.walkBody`'s pieces for the `SimR` side of each bind | `layout.committed 4 = some` (column 4 is committed: a constant); `onStackRust` filters as `onStack` (`LayoutRust.Rel.placements`) | 200 to 400 |

Model total: about 1.2k to 2.2k lines, C1 about 150 to 300 of them (the scope's 1.7k to 3k, less what exists: the bus, the table sumcheck, the WHIR fold rounds and queries, the Keccak layer, step 1).

## Tracks

C1 first (one batch, no `Comp` proofs); then four, in parallel; D last.

* **A, layout to public input (steps 2 to 5)**: `Comp.commit`, the bus's side conditions, `Comp.tablePhase`, `Comp.publicInput`, and C1's `Returns` of steps 3 to 5: `ClaimSized` of the bus's, the tables' and the public input's claims (`memoryLow`/`bytecodeLow` against the push depth, `point.take height` with `values.length = width`, `publicPoint`), `EvalShaped`. About 250 to 400 lines. One file per step, `Model/Complete/*.lean`.
* **B, Keccak and ring switch (steps 6, 7a)**: `Comp.verifyKeccak` and its pieces, `Comp.keccakPhase`, `Comp.ringSwitch`, and C1's `Returns` of step 6: `ClaimSized` of the outputs' claim (`rLow ++ inst.drop 4 ++ slot`: `logSteps + 6`, `qkeccak`'s variables) and `RingSized`. It consumes `EvalShaped` (stated in C1, proved by A). Check `Model/KeccakGkr.lean` for a `getD` on an `Option` helper first (`scope-completeness.md`, risk 4). About 300 to 450 lines.
* **C, the stacked opening (step 7b)**: the proofs of C1's `StackClaimComp` and `GluedComp` constructors, the final-level `decide`, `Comp.whirLevels` by induction on the ladder as `SimRoots.whirLevels`, `Comp.verifyStackedOpening`. The largest; split by level kind (non-final, final) if it stalls. About 400 to 800 lines.
* **D, assembly (step 8)**: write it first against the other tracks' theorems as hypotheses (their statements frozen in C1), so that it only needs the names filled when they land. About 200 to 400 lines.

Every track: new modules only (`Model/Complete/<Step>.lean`, each importing `Model.Walk`); never edit `Model/*.lean` (they rebuild every mirror's dependents); `#guard_msgs in #print axioms` on each `Comp` theorem; `lake build` of the new modules only.
