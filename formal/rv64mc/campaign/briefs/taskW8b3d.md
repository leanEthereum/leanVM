# Wave 8, track B3d (MainSpecB: walk with no abort)

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3d`, base the B3b merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3d/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/defences/runW8b3a.md` (the plan for `walk`: `PreB`, the budget `wB`, the 11 own aborts and their refutations, the cut points, the four-worker split; and its coordinator note's corrections: the S5 column-claims loop's per-row `NEXT` bound), `notes/walk-obligations.md` and the notes after the "No-abort contracts" table (every callee's no-abort contract to use and what `walk` owes it, with the site labels), `Proof/Walk*/` (`WalkT`'s cuts), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `walk` 42's `PreB` and closed budget `wB` (proved below `2^30` with `Fits` stated so nothing compounds; record its headroom against `heapEnd - heapStart` for `main`), and the join invariants (`WalkT`'s cuts extended with the `NEXT` prefix, the ground state, `StreamPlaced`, the shape facts), fixed in one definitions file.
2. `walk`'s parts with no abort against them, by the plan's split (up to four parallel subagents, W-A to W-D), discharging every callee's precondition listed in `notes/walk-obligations.md` (No abort) and refuting the 11 own aborts.
3. `total`, `preB_lower`, `within`, `Table` theorems; then `verify_execution` 214 (a tail call) with no abort.
