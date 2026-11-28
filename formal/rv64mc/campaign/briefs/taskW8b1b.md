# Wave 8, track B1b (MainSpecB: field and multilinear leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1b`, base `50d5fdb15` (B0 merged). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1b/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspecB.md` in full (table row "T2 field/multilinear"), B0's defence `defences/runW8b0.md` (both rounds; its "Not done" has the plan for `eq_kernel`), the recipe in `notes/total-correctness.md`, `Core/HoldsB.lean`, `Proof/Runtime/WinB.lean`, `FoldRowB`, `NovelBasisB`.

Each item: a no-abort second contract (`HoldsT` with no stop; `Fits env B` where it allocates; `Placed` for heap inputs; a `preB_lower` lemma), beside the existing total one, proved from the total proof's skeleton, with a `Table` theorem in `Table/BoolB1b*.lean` and a `within` corollary. Track B1a proves the allocation leaves (`reserve`, `from_elem`, `grow_one`) at the same time: where you need one before it lands, take its no-abort contract as a stated hypothesis (as B0's `NovelBasisB` took `ReserveSpecB`) with the exact statement B1a will prove (coordinate through the defence: name it, state it once in a small shared module of yours, say so). Rows go in `notes/total-status.md`'s "No-abort contracts" table (B1a creates it; if it is absent in your branch create it the same way, the merge will join them).

## List, in order

1. `eq_kernel` 137 (B0's plan), the non-allocating field leaves with panic sites (`dot` 28, `eq_eval` 98, `poly_eval` 108, `index_mle` 156, `padding_weight` 164, `ring_psi` 135, the `E::sum`s with bounds checks), `Scaled::mul` 95.
2. `Scaled::new` 96, `powers` 53, `selector_point` 102, `stack_point` 131, `eq_above` 101.
3. `multilinear_eval` 59 and 90.
