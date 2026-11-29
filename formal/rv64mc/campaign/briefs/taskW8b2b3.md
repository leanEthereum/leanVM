# Wave 8, track B2b (MainSpecB: Keccak), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b3`, base `a96782b85`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2b3/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2b.md` first, then `defences/runW8b2b2.md` (its plan for `Keccak::open`'s head) and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2b2-R1.md`, and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `Keccak::open` 139: its head parts and `total` (the plan's `PreB`), over batch 2's loop nest.
2. `verify_layer` 138 with no abort (batch 1's plan, `nextScalarsWE`), as budget allows.
