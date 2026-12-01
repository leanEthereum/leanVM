# Wave 8, track B1e (MainSpecB: layout), batch 7

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e7`, base `2c1e949fd`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e7/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e6.md` (its plan for `Flushes::pair`), `runW8b1e5.md` (the lowered-heap-end technique of `AddScaledB.outerB`), and P5's functional flushes (`Table/LayoutP8P5f`: `state_derived`, `state_step`). Build before each commit and check its exit status.

## List, in order

1. `Flushes::pair` 200: lowering lemmas for `FlushesT`, `MInv` and the continuations, then `stores` and `mid` run at a lowered heap end, the two `grow_one`s over `BoolB1a2.growOneVecFormB`.
2. `state_derived` 194, `state_step` 205 (over P5's functional contracts where values are needed).
3. `counted` 198, `memory` 197, `memory_if` 210, `memory_cols` 196, `Flushes::bytecode` 195 as budget allows (they wait on `concat` 199 and `spec_extend` 202's no-abort contracts: state them if needed, and say so).
