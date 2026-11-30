# Wave 8, track P5 (layout), batch 13: the builders' robust contracts

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5m`, base the P5 batch 12 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5m/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8p5l.md` with its coordinator note, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5l-R1.md` (its recommended route), `Proof/Layout/FlushesRobust.lean`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`tables` 175's functional proof rests on `FlushesRobust.SpecR` for 188 to 191. Discharge them by the review's route, not by threading `FR` itself.

## List, in order

1. The lower-bounded vocabulary: a `FlushesIn`/`HeldIn` variant whose every region has `N ≤ lo`, the same for `Form` arguments, and the generic lemma giving `SpecR` from it plus the outer buffers' freshness from the T post's `FFoot` (via `coordsIn_move`). Prove the generic lemma first, so the target is fixed.
2. Second F contracts over `N` for the seven callees, leaves first: `pair` (preserves the bound), `state_derived`, `state_step`, `counted`, `bytecode`, `memory`, `memory_if`, `memory_cols`. Each re-run adds `N ≤ lo` wherever a region is built or combined (the F proofs already compute concrete `lo`s, e.g. `CountedF.coordsIn_lo`). You may use up to four parallel subagents for disjoint callees, each told the build rules.
3. The four builders' second F contracts at `N` = their entry `NEXT`, then `SpecR` for each, then `tables`' `Table` theorems without the four hypotheses (a second theorem beside `LayoutP8P5l.tablesF`), and row 175's "(conditional)" removed.
