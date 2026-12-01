# Wave 8, track P3c (WHIR leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3c`, base `bfdb15178`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3c/DEFENCE.md`. Read `W8common.md` first, then P3b's defence `defences/runW8p3b.md` and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3b-R1.md` (`EBufW`, the `F`/`W` pattern, the plan for `StackWeight::evaluate` in its "Not done"), P0's `defences/runW8p0.md` (the recipe), `scope-mainspec.md` (Appendix A), `notes/status.md`'s Whir family.

## List, in order

1. `StackWeight::evaluate` 99, windowed and with no hypothesis left: re-run `StackWeightEvaluateT` with functional callees (`RingWeightEvaluateW.FnT`, `EqEvalOwnT.specT`, `EqAboveT.specT`, `EMulT`), one variant at a time (P3b's plan). Its old `Table/Whir.stackWeightEvaluate` is vacuous (it takes the false `RingWeight.spec`); say so in its row once yours lands.
2. A one-word-per-element analogue of `EBufW.store` for `Vec<K>` (in its own module), then `Subspace::at` 79.
3. `derive_config` 75 (integer level; `MainSpecB` also needs its output exactly: `mu ∈ [2,5]` at the last level, `fold ≤ 2^mu`, levels at most 6; state the post so both can use it).
