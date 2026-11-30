# Wave 8, track P5 (layout), batch 15: build_layout

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5o`, base the P5 batch 14 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5o/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8p5n.md` (its plan for 45: the invariants `OIF k`, `S257F k`, `MSF`, `P338F`, `PR n`, the four worker groups and the prelude, the missing `PlacementNextF` 183, the Model lemmas; and the coordinator note), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5n-R1.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The prelude: `PlacementNextF` (183) functionally, the `busBlocksRust` fold-step lemma, and the join invariants fixed in one definitions file.
2. `build_layout` 45 functionally by the plan's four worker groups (up to four parallel subagents, disjoint parts against the fixed invariants, each told the build rules), discharging `extend_trusted`'s `ExtraF` and `stack`'s kappa bound at their sites, the post the layout equal to `Model.buildLayoutRust`'s, so `LayoutOk` follows by `buildLayoutRust_ok` (with `rows.length = 6` as the caller's precondition). Its windowed contract beside the first `BuildLayout.spec`, which is probably unprovable.
