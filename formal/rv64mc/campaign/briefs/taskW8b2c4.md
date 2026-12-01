# Wave 8, track B2c (MainSpecB: bus), batch 4: table_sumcheck

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c4`, base the B2c batch 3 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c4/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `taskW8b2c2.md`, then `defences/runW8b2c.md`, `runW8b2c2.md` (the 54 plan: aborts, P1 to P5, budget, cut points; N3) and `runW8b2c3.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. 54's precondition designed and stated (P1 to P5, P4 over `FormsAt`/`FormIdxOk`; the block-coordinate fact from `buildLayoutRust_idxOk` carried as a field beside `LayoutOk`, established at `build_layout`'s contract), and its budget, proved below `2^30` under the image's bounds.
2. `table_sumcheck` 54 with no abort: `TableSumcheckT`'s 15 parts copied against fixed join invariants (you may use up to four parallel subagents for disjoint parts), `total`, `preB_lower`, `within`, `Table` theorems.
