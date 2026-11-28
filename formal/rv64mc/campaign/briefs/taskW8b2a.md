# Wave 8, track B2a (MainSpecB: WHIR and ring switch), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a`, base `ccfe355ab`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2a/DEFENCE.md`. Read `W8common.md` and `taskW8b1a.md` first (same deliverables, `Table/BoolB2a*.lean`), then `scope-mainspecB.md` (row "T6 WHIR and ring switch"), the B tracks' defences (`defences/runW8b0.md`, `runW8b1a.md`, `runW8b1a2.md`, `runW8b1b*.md`, `runW8b1c*.md`, `runW8b1e*.md`: `HoldsT.of_holds_lower`, `Env.raise`, the doubling grows), and the `MainSpec` WHIR track's functional contracts (`Table/WhirP8P3*`: `deriveConfigF` with `last_fold_le` and `shape`, `subspaceNewF`, `subspaceAtFT`, `inducedWeightF`, `ringWeightF`, `extRowF`, `novelBasisF`), which give the value facts no-abort proofs need. Build before each commit and check its exit status.

## List, in order

`derive_config` 75 (its output's shape, `mu ∈ [2,5]` at the last level, `fold ≤ 2^mu`), `sample_queries` 77, `subspace_roots` 126 and `Subspace::new` 76, `Subspace::at` 79, `novel_eval` 80, `ext_row` 82, `ring_weight` 103 and `StackWeight::evaluate` 99, `RingWeight::evaluate` 100, `ring_coefficients` 133, `ring_target` 134, `induced_weight` 97, `GluedWeight::evaluate` 89, as budget allows. B0 did `fold_row` 83 and `novel_basis` 116.
