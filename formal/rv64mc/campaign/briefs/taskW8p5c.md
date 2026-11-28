# Wave 8, track P5 (layout), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5c`, base `0b9b9f2f1` (batch 2 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5c/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first (same rules), then `defences/runW8p5.md`, `runW8p5b.md` (with its coordinator note) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5b-R1.md`, B1a's `defences/runW8b1a2.md` (its coordinator note: the `Form` shape bound `MainSpecB` needs), P4's defect patterns (`defences/runW8p4.md`).

## List, in order

1. `Form::add` 193 and `Form::add_scaled` 163 (its post gives `FormIn` or `FormT` for its result, which `verify_bus_balance` 770 needs for `Form::evaluate`'s second contract, and the terms count, for B1a's budget).
2. `Form::sum`s 204, 207, 211, 203 and `layout_limb` 209.
3. `Flushes::state_derived` 194 (its owed condition is in row 194), `state_step` 205, `counted` 198, `memory` 197, as budget allows.
