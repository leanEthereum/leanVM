# Wave 8, track P6 (bus), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6d`, base the P6 batch 3 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6d/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `taskW8p6.md`, then `defences/runW8p6c.md` (its plan for 174, and the coordinator note: record every measurement with its command), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `stack_offsets` 174 functionally, per the plan: `StackOffsetsT`'s six loop parts re-run with value invariants (the running maximum as `foldl max`, the offsets buffer as the `stackPass`/`stackStep` folds' state, the cursor's `log2CeilRust`).
2. `bus_layout` 150 functionally, over 174, as far as it goes.
