# Wave 8, track B2c (MainSpecB: bus), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c3`, base the B2c batch 2 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c3/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `taskW8b2c2.md`, then `defences/runW8b2c2.md` (its R1-1 four-step fix, its 54 plan with N3, and the coordinator note), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2c2-R1.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. 152's values length (R1-1), by the four steps: second contracts for `next_scalars` and `multilinear_eval` stating an error's first payload word is not `usize::MAX` (from their functional contracts by `HoldsT.of_holds_post` where possible); the shunts 171 and 172 carrying "`None` with `start < end` implies the residual is an error"; then a second 152 contract whose `PostB` adds `len(m'[a0+56]) = 3` on `Ok`.
2. `table_sumcheck` 54 with no abort, per the plan (`FormEvaluateBG`, `FormIdxGlue`, the layout's index fact carried beside `LayoutOk` from `buildLayoutRust_idxOk`), its budget proved below `2^30`. You may use up to four parallel subagents for disjoint parts against fixed join invariants.
