# Wave 8, track P5 (layout), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5d`, base `c51aaf0f8`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5d/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5c.md` (with its coordinator note; `SelfV`, `Sep`, `OthV`), `runW8p5b.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5c-R1.md`.

## List, in order

1. Second contracts of the `Form` builders `Form::term` 167, `constant` 162, `col` 179, `prod` 192 that produce `SelfV` (with `Sep`), so that `add`/`add_scaled`'s callers can meet their preconditions.
2. The `Form::sum`s 204, 207, 211, 203 and `layout_limb` 209 (accumulator `SelfV`, each summand `OthV`).
3. `Flushes::state_derived` 194 (row 194's owed condition), `state_step` 205, `counted` 198, `memory` 197, as budget allows.
