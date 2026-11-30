# Wave 8, track B2c (MainSpecB: bus), batch 5: verify_bus_balance

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c5`, base the B2c batch 4 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c5/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then `defences/runW8b2c.md` (the plan for 48), `runW8b2c2.md`, `runW8b2c3.md`, `runW8b2c4.md` with their coordinator notes, the notes after the no-abort table in `notes/total-status.md` (what 48 owes 152 and 54), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `LayoutOkI`'s `heights` field (each table height is the `logRows` of one of its push blocks), proved from `buildLayoutRust`, and the lemma giving 54's P1 from it and the push layout's depth.
2. The missing callee contracts 48 needs with no abort: `from_elem::<Vec<Form>>` 160, and a heap-use corollary for `E::sum` 34 (and any other the plan lists).
3. `verify_bus_balance` 48 with no abort: its `PreB` and budget (below `2^30`), its parts copied from `BusBalT` against fixed join invariants (up to four parallel subagents), discharging 152's (`GkrBV.specBV`, `ValLen` carried from 166 to 786/791), 54's (`Shape`), 155's, 158's and 130's preconditions inside; `total`, `preB_lower`, `within`, `Table` theorems.
