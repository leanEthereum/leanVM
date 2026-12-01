# Wave 8, track P3g (WHIR weights), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3g`, base `c51aaf0f8`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3g/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3f.md` (its plan for `induced_weight` in "Not done"), `runW8p3c.md` (`RingWeightEvaluateW`, the windowed re-proof pattern `GluedWeightEvaluateW` should follow), `runW8p3e.md`.

## List, in order

1. `induced_weight` 97 (the slices' contents, the subspace from `SubspaceNewW`, `what` from `SubspaceAtW.FnT`, product and total as `E` folds; the limb lemma for `1 + mulKE c (1 + v)`; the `Err` path).
2. `GluedWeight::evaluate` 89, windowed (`GluedWeightEvaluateW`), with no hypothesis left.
3. `verify_stacked_opening`'s closure 88 (`evaluate_basis`), over 99 and 89.
