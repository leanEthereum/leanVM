# Wave 8, track B2a (MainSpecB: WHIR), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a4`, base `87261bad3`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2a4/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b2a.md` first, then `defences/runW8b2a3.md` (its plan for `ring_switch` and the closures), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b2a3-R1.md`, and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

`ring_switch` 61 (its post promising `Ground false` after `samples`), `verify_stacked_opening`'s closures 88 (over `StackClaimsOk`) and 86 (owing 89's precondition per glued claim), then a plan for `verify_whir`'s main closure 74 and `verify_stacked_opening` 66 with no abort.
