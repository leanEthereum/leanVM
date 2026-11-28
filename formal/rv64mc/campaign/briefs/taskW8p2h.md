# Wave 8, track P2h (transcript: next_scalars and the sumchecks), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2h`, base `c3380ab3a`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2h/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2g.md` and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2g-R1.md` (R1-2: `reserve`'s alignment), P4's `defences/runW8p4.md` (`Spec/Transcript/SumcheckS`: `sumcheck` and `sumcheck_round_poly` called from read-only slices), rows 38, 44, 85, 107 of `notes/status.md`. Build before each commit and check its exit status.

## List, in order

1. A corrected `reserve` contract (for `Vec<E>`, 38) stating the grown block is 8-aligned (the binary's `finish_grow` allocates through `alloc`), proved at the image beside `AllocP8P1.reserveE`.
2. `next_scalars` 44 functionally (`Spec/Transcript/NextScalars`).
3. `sumcheck_round_poly` 107 and `sumcheck` 85 against `SumcheckS`'s corrected contracts.
