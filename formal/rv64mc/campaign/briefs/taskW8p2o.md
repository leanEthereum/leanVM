# Wave 8, track P2o (Keccak GKR), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p2o`, base the P2m/P2n merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2o/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end, above all the two-sided contracts rule), then `defences/runW8p2m.md` with its coordinator note (`verify_layer`'s `FnTP` and `Table/KeccakP8P2n`), `campaign/scope-completeness.md` (Section 2), the existing total and no-abort proofs of `open` and `verify_keccak` (`Proof/Keccak/OpenT`, `OpenB`, `VerifyKeccakT`, `VerifyKeccakB` and their parts: their cut points and join invariants are reusable), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `open` 139 functionally, two-sided (`Err` exactly when the Model's run is `none`), its static `InData`/`InStatic` facts at sites 288 and 450 (`optionsAt_nones`).
2. `verify_keccak` 60 functionally, two-sided, over `verify_layer`'s `FnTP` in its layer loop (discharging `c.point ≠ []` and the 1600 weights from `KeccakSized` carried through the loop), and `open`.
