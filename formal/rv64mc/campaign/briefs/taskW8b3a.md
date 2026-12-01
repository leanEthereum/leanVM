# Wave 8, track B3a (MainSpecB: top level), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3a`, base `3fe21e2f5` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3a/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/scope-mainspecB.md` (track T9 and `main`'s decoder), `notes/walk-obligations.md`, the notes after the "No-abort contracts" table in `notes/total-status.md`, `Final/MainSpecB.lean` and `Final/HeadlineW.lean`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `Input::word` 4 and `Input::digest` 5 with no abort (their budgets proved below `2^30`).
2. A plan for `walk` 42, `verify_execution` 214 and `main` 7 with no abort, toward `MainSpecB`: `walk`'s `PreB` and budget (the sum of its callees', each proved below the heap; how close the total comes to `heapEnd - heapStart`, given `verify_bus_balance`'s about 7.5e8 at depth 63), every callee obligation in `notes/walk-obligations.md` and the table notes with where `walk` gets it, the cut points from `WalkT`/`Proof/Walk`, and a split for parallel workers. Write it into the defence; state no Lean statement for 42, 214 or 7 yet.
