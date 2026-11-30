# Wave 8, track B1e (MainSpecB: layout), batch 12

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e12`, base the P5 batch 11 merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e12/DEFENCE.md`. Read `W8common.md` (with its heartbeat and ledger rules at the end), `taskW8b1a.md`, then `defences/runW8b1e11.md` (its plans for 187, 175 and 45), `defences/runW8p5k.md` with its coordinator note, the reviews `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1e11-R1.md` and `review-w8p5k-R1.md`, and the pitfalls in `campaign/PROVING.md` (closed `Nat` sums; `omega` recursion depth on trivial goals). Build before each commit and check its exit status.

## List, in order

1. `flushes_keccak` 187 with no abort: re-run P5's parts (`FlushesKeccakBcF`, `BodyF`, `StepF`: the invariants `OMemF`, `IMemF`, `IRegsF` give each call's `Form` arguments as Model values) with the callees' no-abort contracts, `NEXT` and `FInv`/`Base` carried through both loops; the budget a closed constant, as for `FlushesDerefB`/`FlushesArithB`.
2. `tables` 175 with no abort, its budget the sum of the callees' (`setB`, `DT`, `JT`, `arT (bcA 0#64)`, `arT (bcA 1#64)`, `from_elem`, `alloc`, 187's), discharging the new `Fits` conjuncts at its sites (127 for 190; 64 and 87 for 188).
3. A plan for `build_layout` 45 (`NEXT` in both loops' invariants).
