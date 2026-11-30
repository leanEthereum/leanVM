# Wave 8, track P7 (WHIR functional), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-partial-p7`, base the P3n/P3o merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p7/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, above all the two-sided contract rule), then `defences/runW8b2a6.md` (74's and 66's no-abort proofs: their invariants `CtxB`, `XB`, `XL`, `GLen`, the joins and parts, which a functional re-run can follow), the specs `Spec/Whir/VerifyWhir*`, `Spec/Whir/VerifyStackedOpening*` (against `Model.verifyWhirRust`/`verifyStackedOpeningRust`), the functional WHIR leaves already proved (`Proof/Whir/*W.lean`: `FoldRowW`, `RingWeightW`, `StackWeightEvaluateW`, `SubspaceAtW`, `DeriveConfigW`, `ExtRowW`, `NovelBasisW`, ...; and `Table/TranscriptP8P3m`'s `ring_switch`, `sumcheck`), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. A plan: the functional cut of 74 against `Model.verifyWhirRust` (a `Rest`-style invariant carrying the run, as `verify_layer`'s), which callees still lack functional contracts (`read_ood` 47, `merkle`'s rows, `GluedWeight::evaluate` 89, `induced_weight` 97, closures 86 and 88), and the join invariants, fixed in a definitions file.
2. The missing callees functionally, leaves first.
3. 74 functionally as far as it goes, two-sided (`Err` exactly when the Model's run is `none`), then 66. You may use up to four parallel subagents for disjoint parts against the fixed invariants.
