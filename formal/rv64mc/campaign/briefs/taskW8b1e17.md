# Wave 8, track B1e (MainSpecB: layout), batch 17: build_layout

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e17`, base the B1e batches 15 and 16 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e17/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8b1e15.md` (batch 16's scoping of 45: 13 of `BuildLayoutT`'s 25 files take `hstop`; the budget linear in `x14` and the count columns), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e16-R1.md`, and the pitfalls in `campaign/PROVING.md` (above all the closed-constant `omega` ones). Build before each commit and check its exit status.

## List, in order

1. `build_layout` 45's budget: a function of `x14` (the rows count) and the tables' count columns, the sum of `tB`, `column_kappas`', `stack`'s and the loops' allocations; the bound on `x14` its caller must supply (from `walk`'s layout checks), and the budget below `2^30` under that bound.
2. `build_layout` 45 with no abort: the 13 `hstop` parts copied with `NEXT` carried (both loops' invariants with a bound growing with the passes done), a no-abort `OuterTn` beside the original, `total`, `preB_lower`, `within`, `Table` theorems. You may use up to four parallel subagents for disjoint parts against fixed join invariants. Stop after a full stage if your context runs short.
