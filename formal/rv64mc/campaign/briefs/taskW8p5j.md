# Wave 8, track P5 (layout), batch 10

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5j`, base `1613ddd02`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5j/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5i.md` (with its coordinator note: the builders' plans, the `tables` plan and its gaps) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5i-R1.md`. Build before each commit and check its exit status.

## List, in order

1. `flushes_deref` 190 (a lemma moving a `Form`'s value through `memcpy`'s post; `SumChainF`, `SumArr3F` with `ValC`/`ArrV` discharged in Lean).
2. `flushes_arith` 188 (its `FlushesArithBaseT.Base` style; the multiply branch over `SumMapF` and the `TOWER_LANES` tables).
3. `flushes_keccak` 187, as budget allows.
