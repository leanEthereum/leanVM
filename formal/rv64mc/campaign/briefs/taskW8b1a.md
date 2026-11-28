# Wave 8, track B1a (MainSpecB: allocation and iterator leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1a`, base `50d5fdb15` (B0 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1a/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspecB.md` in full (table row "T1 alloc/iter"), B0's defence `defences/runW8b0.md` (both rounds), the recipe in `notes/total-correctness.md`, `Core/HoldsB.lean`, `Proof/Runtime/WinB.lean`, `AllocB`, `BoxNewUninitB`, `ReserveB`.

Each item: a no-abort second contract (`HoldsT` with no stop, `Fits env B` in the precondition where it allocates, `Placed` for heap inputs, a `preB_lower` lemma for `HoldsT.within`), beside the existing total one, proved from the total proof's skeleton, with a `Table` theorem in `Table/BoolB1a*.lean` and a `within` corollary (heap use). Rows go in `notes/total-status.md`'s legend or a new "No-abort contracts" table there (create it, one row per function, columns as the total table's).

## List, in order

1. `finish_grow` 41, `grow_amortized` 40, `do_reserve_and_handle` 39, then `ReserveB.ReserveSpecB` proved for every `reserve` (38, 115, 117, 124, 169, 173, 178), then `NovelBasisB`'s `Table` theorem (B0 left it waiting on this; also wrap `allocB` with `within` for its `hac`).
2. `try_allocate_in` 3 and 37; the `grow_one`s (62, 65, 81, 91, 92, 118, 125, 129, 147, 166, 201, 221, 222).
3. The `from_elem`s (58, 84, 159, 160), the `clone`s (55, 165, 168), then as many of the rest of the row's list as budget allows, in its order.
