# Wave 8, track B3b (MainSpecB: walk's prerequisites), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3b`, base `3fe21e2f5` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3b/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), then the B3a defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3a/DEFENCE.md` (its plan for `walk`, the budget table, the prerequisites list), `notes/walk-obligations.md`, the notes after the "No-abort contracts" table, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `table_sumcheck` 54's third, shape-only no-abort contract `RowsLen` (the row count 6 and each row's value length), beside `TableSumcheckB`, as `walk`'s checks at pcs 1052 and 1058 need.
2. Budget-0, `NEXT`-kept no-abort theorems (by `HoldsT.within` at budget 0 where the precondition allows, else from a `NEXT`-keeping partial contract by `of_holds`) for `Transcript::new`, `halves`, `committed`, `grinding_bits`, `finish` and the three drop glues `walk` calls.
3. A closed `vkB n 12 < 2^30` lemma for `verify_keccak`'s budget at the image's shape.
4. `extend_desugared` 64 with no abort (its budget below `2^30`), as far as it goes.
