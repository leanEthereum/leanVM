# Wave 8, track B2c (MainSpecB: bus), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c2`, base the B2c batch 1 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c2/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), `taskW8b2c.md`, then `defences/runW8b2c.md` (its plans for 54, 152 and 48, and the coordinator note), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2c-R1.md`, `Proof/Layout/FormAddG.lean` (the memory-reading, ghost-free form), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status. Measure heartbeats with `#count_heartbeats`.

## List, in order

1. `verify_gkr_grand_products` 152 with no abort, per the plan (every callee has a no-abort contract; ground state none, the stream `Placed`, `depth < 64`, a budget quadratic in the depth).
2. For 54: `FormEvaluateB`'s memory-reading ghost-free form (via `HoldsT.exists_ghost`, as `FormAddG`), and the three glue lemmas (a form in memory to `ESumFormB.IdxOk`; index bounds kept by `add_scaled`; lifting over `FormsAt`), from `LayoutOkB.FormIdxOk`, `tablesRust_idxOk` and `LayoutOk.tables`.
3. `table_sumcheck` 54 with no abort, by `TableSumcheckT`'s parts against fixed join invariants (you may use up to four parallel subagents for disjoint parts, each told the build rules), as far as it goes.
