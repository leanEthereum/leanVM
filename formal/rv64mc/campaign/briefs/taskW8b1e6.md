# Wave 8, track B1e (MainSpecB: layout), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e6`, base `501a30ffe`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e6/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md`, `taskW8b1e.md` and `taskW8b1e5.md` first, then `defences/runW8b1e5.md` and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e5-R1.md` (R5-2: plain-`env` wrappers), the merged functional contracts of P5 batch 5 (`Table/LayoutP8P5e`: `sumFlatF`, `sumChainF`, `layoutLimbF`). Build before each commit and check its exit status.

## List, in order

1. Plain-`env` (`…E`) wrappers of `BoolB1e5`'s theorems through `Env.raise` (review R5-2).
2. `Form::sum`s 211 and 203, `layout_limb` 209 (over P5e's functional contracts, as 204 was done).
3. `Flushes::pair` 200 (lowering lemmas for `FlushesT` and `MInv`), then the other `Flushes` helpers 198, 194, 205, 197, 210, 196, 195 as budget allows.
