# Wave 8, track B3e: table_sumcheck's row points with no abort

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3e`, base `50e72d618` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3e/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/defences/runW8b3b.md` (`TableSumcheckBL.specL` with `RowsLen`, and `specLF` with `RowsPt` over the functional precondition), the B3d defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3d/DEFENCE.md` (what `walk`'s `S4B` needs, and the `split_at` panic at 506), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List

1. A no-abort contract of `table_sumcheck` 54 stating `RowsPt` (each row's point `heights[j]` long, its values `tables[j].width` long), under `TableSumcheckB.PreB` alone (no functional precondition), by carrying the points' lengths through `TableSumcheckBL`'s parts; its `Table` theorems.
2. Whatever `walk`'s `S4B` additionally needs to refute the `split_at` panic at 506, if it is a fact about 54's result.
