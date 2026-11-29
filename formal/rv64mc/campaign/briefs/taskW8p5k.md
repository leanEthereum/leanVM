# Wave 8, track P5 (layout), batch 11

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5k`, base `a9775fb94`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5k/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5j.md` (its plan for `flushes_keccak`), `runW8p5i.md` (the `tables` plan and its coordinator note), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `flushes_keccak` 187 (a loop invariant over `foldl keccakCellRust`; `layout_limb` and `memory_if` at loop-index-dependent instances by ghosts chosen from memory, `HoldsT.exists_ghost`).
2. `tables` 175, as budget allows.
