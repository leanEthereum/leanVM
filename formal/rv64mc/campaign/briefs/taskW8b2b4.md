# Wave 8, track B2b (MainSpecB: Keccak), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b4`, base `654872d65`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2b4/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2b.md` first, then `defences/runW8b2b3.md` (its lessons for `verify_layer`), `runW8b2b.md` (batch 1's plan), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2b3-R1.md`, and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

`verify_layer` 138 with no abort (its post giving `verify_keccak` the point's length and the ground tag), then a plan for `verify_keccak` 60.
