# Wave 8, track B2b (MainSpecB: Keccak), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b2`, base `1ac99b2ac`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2b2/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2b.md` first, then `defences/runW8b2b.md` (its plan for 138, 139, 60 and the `next_scalars` finding) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2b-R1.md`. Build before each commit and check its exit status.

## List, in order

1. `next_scalars`' second no-abort post with the result's length equal to `count` on `Ok` (the plan's loop-count route).
2. `Keccak::open` 139.
3. `verify_layer` 138 (the plan's `ClaimOk`), as budget allows.
