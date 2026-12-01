# Wave 8, track P3n (bytecode), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3n`, base the P3m merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3n/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/scope-mainspec.md` (what `MainSpec` needs of the bytecode: `BytecodeOk`), the bytecode rows of `notes/status.md` (215 to 220, 161, 23), the existing total and no-abort proofs of these functions (`Proof/Bytecode/*T.lean`, `*B.lean`) and their specs (`Spec/Bytecode/`), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order (leaves first)

1. `counting_sort` 220 and 219, `group_by_word` 218, `block_members` 217 functionally (each a functional total `FnT` and windowed `specW` by `ofT`, over the T proofs' cut points; the doubling grow forms `GroupByWordGrowB` already exist for the push loops).
2. `Bytecode::new` 215 functionally, giving `BytecodeOk` of the Model's `Bytecode::new`.
3. `<E>::sum` 23 and `Bytecode::evaluate` 161 functionally, if time remains.
