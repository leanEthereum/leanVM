# Wave 8, track P6 (bus), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6b`, base the P6 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6b/DEFENCE.md`. Read `W8common.md` and `taskW8p6.md` first, then `defences/runW8p6.md` (its "Not done" and plan), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p6-R1.md` (with its probe `w8p6/BoundProbe2.lean`), and the `rv_closeT` and closed-`Nat`-sum pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status. Measure every heartbeat raise and set it at about 1.5x the use.

## List, in order

1. `Bound.of_layoutOk` (from `LayoutOk.vars`, per the review's probe); update row 130. Refresh the plan's blocker table: `from_elem::<E>` 58 (`Table/FieldP8P3k.fromElemEF`) and `eq_kernel` 137 (`Table/MultilinearP8P2k.eqKernelF`) are merged.
2. `try_map` 153 functionally, per the plan (`ArrayAt ColumnClaimAt`, what `ClaimsFromW.PreF` asks).
3. The framework closure 158, per the plan (cut at each `dot` call).
4. Optional, if quick: a machine-checked refutation of the first `StackPoint.spec` (R1-4: `StackPointB` with it at the crafted entry `stack_log = 0`, `variables = 2^64 - 1`, `pt = []`, as `DigestScratch` does).
5. If time remains: `stack_offsets` 174 functionally, then `bus_layout` 150.
