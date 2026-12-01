# Wave 8, track B1e (MainSpecB: layout), batch 13: the capacity fix

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b1e12` (continue it), head `d1aa0e473`. Defence: append a section to `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1e12/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end: coarse commits, measured heartbeats, no-abort budgets shown below the heap, ledger rows), `taskW8b1e12.md`, then that defence in full, above all sections R2-2 and R3 (where the capacity is lost and the plan), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`flushes_keccak` 187's no-abort contract on this branch is vacuous (`FlushesKeccakB.preB_false`: `kT bcK > 2^64`), because `pair`'s charge compounds over 26 cells. Bounding each buffer's capacity by its length makes it additive.

## List, in order

1. `PairCapB`: a second `pair` no-abort contract whose post adds the capacity step for both buffers (`fresh ∧ len₀ = cap₀ ∧ CapBound cap₀ (cap₀+1) cap`, else kept), per R3: copies of `MInv`, `SInv1`, `SInv60`, `SInv2` and `fin`, then `callB`, `storesB`, `midB`, `total`, `preB_lower`, `within` re-run. No existing statement changes.
2. Second contracts for `counted`, `memory` and `memory_if` threading `cap ≤ C + 2·len + 8`, with their lowered-heap `Table` instances.
3. 187's `pair` steps and cell arithmetic redone over them so `kT` is additive; `kT bcK < 2^30` in `Table/BoolB1eFits` (with `heap_room`); the ledger row's `vacuous` mark removed.

Track P5 may later need a robustness form (`FR`) of the same callees for `tables`' functional proof; keep your second contracts self-contained so either can be added beside the other. If your context runs short, stop after a full item, commit it, and say exactly where you stopped.
