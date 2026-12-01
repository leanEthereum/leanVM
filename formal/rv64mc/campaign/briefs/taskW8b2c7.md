# Wave 8, track B2c batch 7: verify_bus_balance's third no-abort contract

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c7`, base `50e72d618` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c7/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/defences/runW8b2c5.md` (48's no-abort proof, squashed at `ef1b2f583`: `Proof/Bus/BusBalB/*`, `PreB`, `PostB`, the parts), the B3d defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3d/DEFENCE.md` (what `walk`'s `P48B` needs of 48), `notes/walk-obligations.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`walk`'s no-abort proof needs, from `verify_bus_balance` 48 unless `Err`, beyond `PostB` (the ground tag and `FormsOut`): the result's point of the push layout's depth, the three totals, and at most four claims each `ClaimOk` (in `walk`'s sense, `Proof/WalkB/Defs.lean` on branch `formal/rv64mc-boolb-b3d`).

## List

1. A third no-abort contract of 48 (beside `BusBalB`'s, no statement change) whose post adds those facts, by restating only the parts from where they are established to the return (the values are already carried in part C/D's invariants or follow from 152's `GkrBV` post and the claims' construction), reusing every other part; its `Table` theorems; its budget unchanged (`bbB`).
