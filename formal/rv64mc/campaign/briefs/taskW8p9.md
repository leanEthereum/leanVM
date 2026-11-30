# Wave 8, track P9: the last functional leaves

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p9`, base `e7fd8af4c` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p9/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, including the two-sided contract rule), the rows of `notes/status.md` for 64, 159 and 206, their existing total and no-abort proofs, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List

1. Functional contracts (each a functional total `FnT` and windowed `specW` by `ofT`, two-sided where a result is returned) for the three functions still class D on `MainSpec`'s path: `Vec<(StackWeight, E)>::extend` 64 (as `walk` calls it, with what `extend_desugared`'s no-abort proof already carries), `Form::from_elem` 159, and 206; their `Table` theorems; rows updated. Record what `walk` owes in `notes/walk-obligations.md`.
