# Wave 8, track P5 (layout), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5f`, base `3ffbbc845`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5f/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5e.md`, `runW8p5d.md`, `runW8p5b.md` (`PairW`, row 194's owed condition), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5e-R1.md`, and the pitfalls at the end of `notes/total-correctness.md`. Build before each commit and check its exit status.

## List, in order

1. Move `HoldsT.exists_ghost` and `and_post` to a new `Core/HoldsTComb.lean` (do not edit existing `Core/` files), keeping the old names as aliases if callers need them.
2. `Flushes::state_derived` 194 (over `PairW.SpecF`), `state_step` 205, `counted` 198 (over `Form` concat 199), `memory` 197, `memory_if` 210, `memory_cols` 196, `Flushes::bytecode` 195, as budget allows.
