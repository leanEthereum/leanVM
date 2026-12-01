# Wave 8, track B1e (MainSpecB: layout), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e3`, base `9eab6eb0e` (batches 1 and 2 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e3/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1e.md` first, then `defences/runW8b1e.md` (both batches), the reviews `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e-R1.md` and `review-w8b1e-R2.md`, and the convention note at the end of `notes/total-correctness.md`.

## List, in order

1. The lowered-environment convention (review R2-2): prove the bridge `env = env.raise.lowerHeap env.heapEnd` (for a heap end at most `0x78000000`) once, so callers of `stackedBlocksBF` can state their `Table` theorems at a plain `env`; or, if that is not simpler, write the convention down and follow it.
2. `stack` 182 (the blocks' bound from `StackedBlocksBF`, a memory invariant `∀ j < nb, B[j] < n` through its parts, `NB` threading as in `BusLayoutB`).
3. `column_kappas` 181.
4. `padding.length = width` of `tablesRust` by `decide +kernel` (review R2-1), pinned, with the other three `tablesRust` theorems pinned too (R2-4).
5. If budget remains: the `stackOffsetsRust_log` induction toward `LayoutOk`.
