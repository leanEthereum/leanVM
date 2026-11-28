# Wave 8, track P3d (derive_config and the WHIR mid layer), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3d`, base `4e459f258`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3d/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3c.md` (with its coordinator note; its "Not done" analysis of `derive_config`) and `runW8p3b.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3c-R1.md`, `scope-mainspec.md` (Appendix A), `scope-mainspecB.md` (row T6: what `MainSpecB` needs of `derive_config`).

## List, in order

1. `WBufW.of_copy` (the analogue of `EBufW.of_copy`, for `grow_one`'s byte-wise copy).
2. `derive_config` 75 with post `PostT ∧ DeriveConfig.Post` (P3c's proposal), so that both campaigns can use it, and a corollary `fold ≤ 2^mu` from `DeriveConfigW.shape`.
3. Then, in this order as budget allows: `novel_eval` 80 (`E::sum` 18 is A), `Subspace::new` 76, `subspace_roots` 126, `ext_row` 82, `induced_weight` 97 (over 79 and 76).
