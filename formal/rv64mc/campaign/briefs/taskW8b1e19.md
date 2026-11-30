# Wave 8, track B1e (MainSpecB: layout), batch 19: build_layout

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e19`, base the B1e batches 17 and 18 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e19/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8b1e17.md` (batch 17's `blBud`, batch 18's contracts for 168 and 176 with `PostKB`, `capB_step`, `etBudget_lt`, what 45 owes), `defences/runW8b1e15.md` (batch 16's scoping of 45: 13 of `BuildLayoutT`'s files take `hstop`), the reviews `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e18-R1.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The join invariants for 45's two loops, fixed in a definitions file: `NEXT ≤ NEXT₀ + prefix(k)` growing with the passes, the three vectors' capacities `≤ capB k` (by `capB_step` and `reserve`'s `CapBound` for `count`), the sources' `FormIn` values from `BoolB1e18.tablesBF`.
2. The 13 `hstop` parts of `BuildLayoutT` copied with no abort against them (you may use up to four parallel subagents for disjoint parts), a no-abort `OuterTn` beside the original, discharging `Captured` and `etBudget_lt`'s hypotheses at the two `extend_trusted` calls.
3. `total`, `preB_lower`, `within`, `Table` theorems under `RowsB` and `Fits blBudget`; the ledger row; the note that `walk` owes `RowsB` and `Fits blBudget`.
