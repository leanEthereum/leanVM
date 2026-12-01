# Wave 8, track B1c (MainSpecB: transcript), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c3`, base `bbe77e9f3`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1c3/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md`, `taskW8b1c.md` first, then `defences/runW8b1c2.md` (its "Not done") and review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1c2-R1.md`, B1b's `defences/runW8b1b2.md` (`concat` 110 now has a no-abort contract: `Table/BoolB1b3.concatVecEB`).

## List, in order

1. `sumcheck_round_poly` 107 (the total proof's parts with the tag carried, `count ≥ 2`, its budget over `concatVecEB` and `nsBudget`).
2. `sumcheck` 85.
3. The review's heartbeat nits on your batch 2 files if cheap (`ScalarsIterB.tail` to 600000, `NextScalarsB.loop` to 800000), in new commits.
