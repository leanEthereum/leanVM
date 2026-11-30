# Wave 8, track P3p, batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3p`, base the P3n/P3o merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3p/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, above all the two-sided contract rule), then `defences/runW8p3n.md` (P3o's `E::sum` 23 and what 161 owes it: `ZipData`), the class-C/D rows of `notes/status.md`, and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `Bytecode::evaluate` 161 functionally (`Model.evaluateRust`), supplying `ZipData` to 23 (the blocks' values from `BytecodeAt`, the weights from `eq_kernel`'s `eqKernelF`).
2. `multilinear_eval::<K>` 59 functionally (two-sided on its `MultilinearSize` error).
3. The remaining small leaves still class C/D on the path: `Vec<E>::clone` 55, `Vec<(StackWeight, E)>::extend` 64, `from_elem` 159/160, the shunts 171, 172, 183 (each stating its residual exactly), as far as they go.
