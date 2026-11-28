# Wave 8, track P3f (WHIR subspaces, continued), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3f`, base `61ed0244b`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3f/DEFENCE.md`. Read `W8common.md` and `taskW8p3e.md` first, then `defences/runW8p3e.md` (its plan for `subspace_roots`: `MemmoveSpecT`'s byte-copy post through `WBufW.of_copy` is enough), `runW8p3d.md`, `runW8p3c.md` and the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p3e-R1.md`.

## List, in order

1. `subspace_roots` 126 (re-run `SubspaceRootsT`'s seven parts with the roots and layers carried).
2. `Subspace::new` 76.
3. `induced_weight` 97 (over 79 and 76), then `GluedWeight::evaluate` 89 with no hypothesis left.
4. `verify_stacked_opening`'s closure 88 (`evaluate_basis`), over 99, if budget remains.
