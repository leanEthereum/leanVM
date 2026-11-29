# Wave 8, track P6 (the bus), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6`, base `654872d65`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p6/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspec.md` (Appendix A rows 48, 54, 130, 150, 152 to 158), P4's `defences/runW8p4.md` (`Spec/Bus/BusR`: `VerifyBusBalance.specR`, `TableSumcheck.specR`), P0's recipe `defences/runW8p0.md`, the `F`/`W` pattern (`runW8p3g.md`), and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. The bus leaves: `verify_bus_balance`'s closures 155 and 158, `try_map` 153, `Vec<ColumnClaim>::from` 154, `ColumnClaim::on_stack` 130 (now that `stack_point` 131 has its contracts), `bus_layout` 150 (specs against the Model where none exist, checked at their call sites).
2. A plan in the defence for `table_sumcheck` 54, `verify_gkr_grand_products` 152 and `verify_bus_balance` 48: cut points, callee contracts present and missing, a batch split.
