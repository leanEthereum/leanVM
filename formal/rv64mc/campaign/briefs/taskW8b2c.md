# Wave 8, track B2c (MainSpecB: bus), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c`, base `be7e486c2` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), `taskW8b1a.md`, `campaign/scope-mainspecB.md` (track T8, and the risks), `notes/total-correctness.md`'s no-abort design, then two finished no-abort batches as models: `defences/runW8b2b4.md` (a large function cut into parts against fixed join invariants) and `defences/runW8b1e11.md`. Also `defences/runW8p6.md` for the bus leaves' functional contracts. Check the `rv_closeT` and closed-`Nat`-sum pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

The bus functions have total (`…T`) contracts; none has a no-abort one yet. Their callees' no-abort contracts exist: `sumcheck` 85, `sumcheck_round_poly` 107, `Bytecode::evaluate` 161, `eq_kernel`, the layout's `stack_offsets` 174 and `bus_layout` 150, `LayoutOk` (`buildLayoutRust_ok`). List what is missing before starting.

## List, in order

1. The leaves: `verify_bus_balance`'s closure 155, `on_stack` 130, the framework closure 158 (cut at each `dot` call if one run is too heavy).
2. `table_sumcheck` 54.
3. A plan for `verify_gkr_grand_products` 152 and `verify_bus_balance` 48: `PreB` (which `LayoutOk`/`BusLayoutOk` facts it needs), the budget, the aborts and what refutes each.
