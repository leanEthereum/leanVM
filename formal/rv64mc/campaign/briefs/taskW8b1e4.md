# Wave 8, track B1e (MainSpecB: layout), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e4`, base `1e562c579`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e4/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e.md`, `runW8b1e3.md`, the reviews `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e3-R1.md` (its nit R3-2: say in `ColumnKappasB.PreB`'s docstring that `sp ≤ a0` serves `op_keep`), and `Proof/Layout/LayoutOkB.lean`'s plan.

## List, in order

1. `LayoutOk`'s proof against the Model: the `stackOffsetsRust_log` induction (`2^s ≤ total` through `stackPass`/`stackStep`, and no wrap), a `BusLayoutOk` beside it, the `tables` and `blocks` fields from `buildLayoutRust`, so that `LayoutOk (buildLayoutRust …)` holds for every admissible size.
2. If budget remains: the start of `build_layout` 45's no-abort contract (its calls to 181, 182, 150, 175 `tables`; which callee contracts are still missing: list them).
