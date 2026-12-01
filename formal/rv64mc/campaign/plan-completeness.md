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

`Comp m P` (`Model/Transcript.lean`): from a transcript with `TState.Inv`, wherever `runK P` returns, `m.run` returns. `Comp.bind hm hs hk` composes it with the step's existing `SimR` (which lines up the intermediate states and values). Done before C0: the transcript primitives, `Comp.verifyGkr`, `Comp.verifyBusBalance`, `Comp.tableSumcheck`, `Comp.sampleQueries`, `Comp.foldRound`, `Comp.readOod` (a WHIR level's inline read, not step 2's), `Comp.verifyLayer`. C0 added `Comp.fail_left`, `Comp.ofOption_liftOption_bind` and `Comp.announced` (step 1).

A Rust-only failure point is one of: a `TM.ofOption` the statement has no counterpart of, a `TM.require` proved by `SimR.require_left`, or a pure helper whose `SimR` uses a `_some` lemma (`eqEvalRust_some`, `dotRust_some`, `multilinearEvalRust_some`, `foldRowRust_some`, `novelEvalRust_some`, `inducedWeightRust_some`, `RingWeightRust.evaluate_some`, `terminalWeightRust_some`). Each needs its success lemma (`…_eq`, several exist) and the length fact that discharges it.

## Batch C1: what the tracks share (`Model/Complete/Invariant.lean`, `Model/Complete/Goals.lean`)

C1 is two modules: `Invariant.lean` (the predicates, the stack bounds, `CompRoots`; proved) and `Goals.lean` (the goals; stated as `def …Goal : Prop`, never proved there). A track proves `theorem … : …Goal`; D proves `theorem … : AssemblyGoal`, and `ModelComplete` is `AssemblyGoal` applied to a `TrackGoals` built from the tracks' theorems (the two are the same statement, `verify` unfolded to `verifyWith (m := Id) keccakF1600`, checked by `example (hA : Model.AssemblyGoal) (hT : Model.TrackGoals) : ModelComplete := hA hT`).

Definitions (`Invariant.lean`): `LayoutBuilt l` (`build_layout` returned `l` on six row counts; `AnnouncedOk.layoutBuilt`, `LayoutBuilt.bounds`), `ClaimSized`, `RingSized`, `EvalShaped` (six rows, `∃ pt` of `max heights` coordinates, `Forall₂` against `tablesRust.zip l.tableLogHeights`: `e.1 = pt.take h ∧ e.1.length = h ∧ e.2.length = width`), `StackClaimComp stackLog c c'` (`StackClaimRel` and `∀ x, x.length = stackLog → c.1.evaluate x = some (c'.1 x)`), `GluedComp logN g g'` (`GluedRel` and evaluation at every `x` of `logN - g.foldStart` coordinates, its level's `mu`), `CompRoots pre m P`.

Proved (`Invariant.lean`): `stackOffsets_size_le`, `placementsOf_le` (the statement's side), `placements_le_stackLog` (`∀ op ∈ l.placements, ∀ p ∈ op, p.variableCount ≤ l.stackLog`, from `buildLayoutRust … = some l`), `framework_le_depth`, `logBytecode_le_pushDepth`, `logMemory_le_pushDepth` (from `LayoutBounds l`), `Comp.toRoots`, `CompRoots.weaken`, `CompRoots.bind`, `CompRoots.bindR`, `CompRoots.bindE`, `CompRoots.commit_bind`, `CompRoots.ofOption_bind`, `CompRoots.bind_pure`; `LayoutBuilt.shape` (from `LayoutBuilt l`: `l.tables = tablesRust`, `l.keccak = keccakShapeOf l.tableLogHeights`, `9 ≤ l.tableLogHeights.getD 5 0`, each placement's `variableCount` its column's kappa in `columnKappas l.logMemory l.logBytecode l.tableLogHeights`, `l.committed 4 = some _`; helpers `placementsOf_variableCount`, `placementsOf_qkeccak`); `Comp.readOodStack` (step 2's read against the statement's `readOod`, a `StackClaim`); `Returns.sumcheck` (`TM.sumcheck`'s point has `eqs.length` coordinates from any transcript, with `Returns.sumcheckLoop`; A and B use it). The out-of-domain point's length is `SimR.readOod`'s post (already exported).

| track | proves | consumes |
| --- | --- | --- |
| A | `CommitGoal`, `BusCompGoal`, `BusReturnsGoal`, `TablePhaseCompGoal`, `TableReturnsGoal`, `TableClaimsSizedGoal`, `PublicInputCompGoal`, `PublicReturnsGoal` | C1's `logBytecode_le_pushDepth`, `logMemory_le_pushDepth`, `LayoutBuilt.bounds`, `LayoutBuilt.shape`, `Returns.sumcheck` |
| B | `KeccakPhaseCompGoal`, `KeccakReturnsGoal`, `RingSwitchCompGoal` | `EvalShaped` as a hypothesis (A's `TableReturnsGoal` produces it), `LayoutBuilt.shape`, `Returns.sumcheck` |
| C | `StackClaimCompEqGoal`, `StackClaimCompOodGoal`, `StackClaimCompRingGoal`, `GluedCompOodGoal`, `GluedCompQueriesGoal`, `StackedOpeningCompGoal` | `CommitGoal` (A), as the hypothesis `StackedOpeningCompGoal` starts with; `CompRoots` and its combinators (`CompRoots.ofOption_bind` among them) |
| D | `AssemblyGoal` | every field of `TrackGoals` (all goals above but the two `GluedComp` ones, which only C uses), `placements_le_stackLog`, `CompRoots.*`, `LayoutBuilt.shape` (`l.committed 4 = some _`), `Comp.announced`, `Comp.readOodStack`, `SimRoots.walkBody`'s pieces |

## The steps, in `walkBodyRust`'s order

| step | `Comp` to prove | rests on | Rust-only points to discharge | size |
| --- | --- | --- | --- | --- |
| 1 announced | `Comp.announced` | `buildLayoutRust_spec` | none: an equality | **done (C0)** |
| 2 commit, ood | `Comp.commit` (`TM.commit` vs `commitStack`: the statement's ladder `some`, the shapes `stackShape`'s), then `Comp.readOodStack` (done, C1) | `commit_succeeds`, `deriveConfigRust_eq` | none | 40 to 80 |
| 3 bus | discharge `Comp.verifyBusBalance`'s hypotheses from `AnnouncedOk`; `BusReturnsGoal` (C1) | `buildLayoutRust_bounds`; `hbw` from `log2Strict`; `hdepth` is C1's `logBytecode_le_pushDepth` | `evaluateRust` (inside, done), `pushLayout.depth < 64` (the statement's too) | 60 to 120 |
| 4 table phase | `Comp.tablePhase`, and `TableReturnsGoal` (C1) | `Comp.grindCheck`, `Comp.sample`, `Comp.tableSumcheck` (done), whose hypotheses are `hh` (six heights), `hf`, `hfl`, `hrow : ∀ f ∈ busForms, f.length = 3` (the bus's `Returns`), `hcp : constraintPowers.length = 2` and `hfp : formPowers.length = 3` (`take 2` and `drop 2` of five powers) | `dotRust (xiPowers.drop n) bus.totals`: lengths `3 = 3` (the bus's `Returns`) | 60 to 100 |
| 5 public input | `Comp.publicInput` | `Comp.sample` | `committed 0 = some` with `0 < variableCount` (`= logMemory ≥ 1`); two `multilinearEvalRust` of 2 values at 1 point | 40 to 70 |
| 6 Keccak | `Comp.verifyKeccak`, `Comp.open`, the layers' `foldlM`, `Comp.keccakPhase` | `Comp.verifyLayer` (done), `KeccakSized` | `evaluations[5]?` (6 tables), `keccakOut + 25 ≤ width` (`40 + 25 ≤ 92`), `verify_keccak`'s shape `require` (`inst.length = logSteps`: the table point is `point.take height`; `4 ≤ logSteps`: floor `9`), `dotRust (lanes.take 25) output`, `atLocalRust`, `linearTransposeRust` (`lt_some`), final `multilinearEvalRust claim.mu low` (`16 = 2^4`) and `dotRust row slices` (`64 = 64`) | 250 to 450 |
| 7a ring switch | `Comp.ringSwitch` | grind, samples | none | 20 |
| 7b stacked opening | `Comp.whirLevels`, `Comp.verifyWhir`, `Comp.verifyStackedOpening` (over C1's `CompRoots`) | `merkle_succeeds`, `finalChecksRust_eq`, `batchedRust_eq`, `SubspaceRust.new_eq`, `LadderFacts`, C1's `StackClaimComp`, `GluedComp`, `placements_le_stackLog`; a new `decide +kernel` over the window (beside `ladderFactsB_window`): at the final level `fold ≤ 2^mu`, tight at `mu = 2`, `fold = 4` for `logN ∈ {16, 20, 24, 28}`, which `finalChecksRust_eq`'s `folded.length ≤ 2^(mu+1)` needs and `LadderFacts` lacks | `TM.merkle`'s `log2_strict` and position check (`leafIndex < 2^64`, `TState.Inv`); `foldRowRust` (one value: the leaf width the Merkle check fixes); `novelEvalRust` at the final level (`2^mu + fold ≤ 2^(mu+1)`: the final level has `mu ∈ 2..5` and folds `4`, the new `decide`); the basis closure and glued weights at the terminal point (length `logN`: `alphas ++ tail`) | 400 to 800 |
| 8 assembly | `Comp.walkBody`, `Comp.walk` (with `finish_succeeds` from `runProof`'s emptiness), the converse of `runProof_of_simRoots`, then `ModelComplete` from `mainVerdictRust_bytecodeWords` and `TState.inv_new` | all of the above, `SimRoots.walkBody`'s pieces for the `SimR` side of each bind | `layout.committed 4 = some` (column 4 is committed: a constant); `onStackRust` filters as `onStack` (`LayoutRust.Rel.placements`) | 200 to 400 |

Model total: about 1.2k to 2.2k lines, C1 about 150 to 300 of them (the scope's 1.7k to 3k, less what exists: the bus, the table sumcheck, the WHIR fold rounds and queries, the Keccak layer, step 1).

## Tracks

C1 first (one batch, no `Comp` proofs); then four, in parallel; D last.

* **A, layout to public input (steps 2 to 5)**: `Comp.commit`, the bus's side conditions, `Comp.tablePhase`, `Comp.publicInput`, and C1's `Returns` of steps 3 to 5: `ClaimSized` of the bus's, the tables' and the public input's claims (`memoryLow`/`bytecodeLow` against the push depth, `point.take height` with `values.length = width`, `publicPoint`), `EvalShaped`. About 250 to 400 lines. One file per step, `Model/Complete/*.lean`.
* **B, Keccak and ring switch (steps 6, 7a)**: `Comp.verifyKeccak` and its pieces, `Comp.keccakPhase`, `Comp.ringSwitch`, and C1's `Returns` of step 6: `ClaimSized` of the outputs' claim (`inst ++ slot`: `logSteps + 6`, `qkeccak`'s variables) and `RingSized`. It consumes `EvalShaped` (stated in C1, proved by A). Check `Model/KeccakGkr.lean` for a `getD` on an `Option` helper first (`scope-completeness.md`, risk 4). About 300 to 450 lines.
* **C, the stacked opening (step 7b)**: the proofs of C1's `StackClaimComp` and `GluedComp` constructors, the final-level `decide`, `Comp.whirLevels` by induction on the ladder as `SimRoots.whirLevels`, `Comp.verifyStackedOpening`. The largest; split by level kind (non-final, final) if it stalls. About 400 to 800 lines.
* **D, assembly (step 8)**: write it first against the other tracks' theorems as hypotheses (their statements frozen in C1), so that it only needs the names filled when they land. The C1 review's `scratchpad/review/c1/D.lean` (`compWalkBody : TrackGoals → … → CompRoots (fun roots ↦ roots = []) (walkBodyRust …) (verifyExecution …)`, compiled against C1) is the starting point; what is left is the top (`finish`, the converse of `runProof_of_simRoots`). A file composing `NoCommit.*` lemmas needs `attribute [local irreducible] NoCommit`, as `Model/Walk.lean` has, or the elaborator times out at `whnf`. About 200 to 400 lines.

Every track: new modules only (`Model/Complete/<Step>.lean`, each importing `Model.Walk`); never edit `Model/*.lean` (they rebuild every mirror's dependents); `#guard_msgs in #print axioms` on each `Comp` theorem; `lake build` of the new modules only.
