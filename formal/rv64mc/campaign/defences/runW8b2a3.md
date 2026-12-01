# Defence: wave 8, track B2a (MainSpecB: WHIR), batch 3

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a3`.
- Base `766652edf`. Head `520ce88a1`.
- Commits (oldest first):
  - `d141c4d8e` feat(formal): rv64mc's ring_coefficients with no abort under a heap budget
  - `f4e46819c` feat(formal): rv64mc's induced_weight with no abort under a heap budget
  - `520ce88a1` feat(formal): rv64mc's GluedWeight::evaluate with no abort under a heap budget

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no abort (B0's recipe: `HoldsT` with no stop, `Fits env B`, `Placed` for heap inputs, a `preB_lower`, a `within` corollary), each at the image in the new `Table/BoolB2a3.lean`, over every `env` with `hd` (clmul table) and `hnext` (none reads the heap's end):

| idx | function | proof | budget | `Table` theorems |
| --- | --- | --- | --- | --- |
| 133 | `ring_coefficients` | `Proof/Whir/RingCoefficientsB.total` (parts `RingCoefficientsB/Parts`: `frobsB`, `prodsB`) | `rcBudget = 1038 + 16 g.len + 8 pass(g.len)`, `pass n = 576 n + 2183` | `ringCoefficientsB/W`; `frobenius8W` (heap use 0) |
| 97 | `induced_weight` | `Proof/Whir/InducedWeightB.total` (parts `InducedWeightB/Parts`: `inner_aB`, `inner_bB`, `innerB`) | `iwBudget = snBudget(message_log) + queries.len() qBudget`, `qBudget = 8 (message_log + 1) + 7` | `inducedWeightB/W` |
| 89 | `GluedWeight::evaluate` | `Proof/Whir/GluedWeightEvaluateB.total` | `gwBudget`: `0` for `Ood`, `iwN message_log queries.len()` for `Queries` | `gluedWeightEvaluateB/W` |

Rows added to `notes/total-status.md`'s "No-abort contracts" table and to `README.md`'s `Proof/` bullet (B list) and `Table/` list.

## Decisions

### D1. `ring_coefficients` (133): the loops restated with `Nx`, the capacity bounded linearly

- **What.** `RingCoefficientsB/Parts.lean`: `pass n = 576 n + 2183`; `Nx env top n k c M := NEXT M + k pass(n) ≤ heapEnd ∧ cap(top - 128) ≤ 64 + 2 c`; `MulW`, `FrobW` (`E::mul`, `frobenius_8` with heap use 0); `frobsB`, `prodsB` (`frobs`, `prods` with invariants `FInv ∧ Nx (k-1) ((9-k) n)`, `MInv ∧ Nx (k-1) ((9-k) n)`). `RingCoefficientsB.lean`: `rcBudget`, `PreB = PreT ∧ Fits rcBudget ∧ Placed f 128`, `specB` (post `RingCoefficientsT.PostT`, out `SretOut`), `CopyW` (`BoolB0.memcpyW`'s shape), `fits_res`/`fits_resF` (a pass's `reserve` fits), `nx_res` (after `reserve`, `Nx` with one pass fewer), `outerB` (invariant `OInv ∧ Nx k ((8-k) n)`), `total`, `preB_lower`, `within`.
- **Why.** `reserve(g.len)` is called inside the eight-pass loop, so the passes and the loops after each `reserve` must carry a bound on `NEXT` (as D3 of batch 1 did for `subspace_roots`). `reserve`'s stated budget grows with the capacity; `ReservePostB` bounds the new capacity by `max(2 cap, len + add, 8)`, and `ReservePost` keeps it when there is room, so by cases (room: kept; no room: `cap < len + n`, so each disjunct is `≤ 2 (len + n)` or `≤ 8`) the capacity stays `≤ 64 + 2 len'` with `len'` the length after the pass. At a pass with `k` left the length is `(8-k) n ≤ 7 n` and the stated budget is `(2 cap + len + n + 8) 16 + 7 ≤ (136 + 36 n) 16 + 7 = pass n`. The entry allocates `64 * 16 + 7 = 1031` (coefficients) and `16 n + 7` (powers): `1038 + 16 n`. The postcondition is `PostT` (free: `fin_ok` proves it) so `ring_switch` needs no separate `and_contract` with the total contract.
- **Claims.** (a) `E::mul` and `frobenius_8` keep `NEXT` (budget-0 `within` over their total contracts: `BoolB1c4.eMulW`, the new `BoolB2a3.frobenius8W`); the products' stores and the length store keep `NEXT` (`heap_ok`, `len_ok`). (b) The handle_error paths are refuted by `AllocSpecB` under `Fits` (no stop in `hal`); `reserve`'s by `ReserveSpecBW` (its `VecT` and `< 2^63` conjuncts were closed by `rv_symT`).
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Whir/RingCoefficientsB.lean` -> `time 15.44 s`, rc 0, no message. `lean-slot.sh --timeout 3000 lake build Rv64mc.Table.BoolB2a3` -> `Build completed successfully (6084 jobs).`, rc 0 (before the commit).
- **Pre at the call site** (`sites2.py ringCoefficients`: `RingSwitch` step 40, `a1 = x20` (`f`), `a2 = x21` (`g`), `g.len = 8`, `ring_switch.rs:90-92`): `PreT` as for the total contract (`RingSwitchT.rc_ok`); `Fits rcBudget` (at `g.len = 8`: `55494`) and `Placed f 128` (`f` is the samples' heap buffer, allocated by `samples`, below `NEXT`) are owed by `ring_switch`'s no-abort contract (not written, see Not done). **Post users:** `ring_switch` reads the coefficients' `VecT` (`PostT`) for `OkW`, and the `within` bound for `ring_target`'s `Fits`.

### D2. `induced_weight` (97): `Nx` carries the queries left and `roots`' length word

- **What.** `InducedWeightB/Parts.lean`: `qBudget regs = 8 (message_log + 1) + 7`; `Nx env top regs d M := NEXT M + d qBudget ≤ heapEnd ∧ M[top - 160] = message_log + 1` (`roots`' length word, the subspace at `sp + 0x30`); `BaseMulW`; `nx_keep`; `inner_aB`, `inner_bB`, `innerB` (`IInv ∧ Nx (d - 1)`). `InducedWeightB.lean`: `iwBudget`, `PlacedS`, `PreB = PreT ∧ Fits iwBudget ∧ PlacedS` (three slices), `specB` (post `True`, out `SretOut ResultE`), `AtW`, `NewW` (the shapes of `BoolB2a.subspaceAtW`, `subspaceNewW`), `fits_at`/`fits_atN`, `nx_at`, `not_out160`, `outerB` (`OInv ∧ Nx d`), `NxN`, `sn_eq`, `nx_new`, `new_okB`, `total`, `preB_lower`, `within`.
- **Why.** `Subspace::at` allocates `8 roots.len() + 7` per query inside the outer loop, and the inner loop returns to it, so every part carries the room for the queries left (batch 2's plan). `saBudget` reads `roots.len()` from memory (`self + 16`), so `Nx` also carries that word, set by `Subspace::new`'s `PostT` (`len = log_n + 1`) and kept by every later call (they write only `what`'s slot at `top - 128 .. top - 104`) and store. At most `queries.len()` queries: the count is `min(queries.len, query_weights.len)` (`OInv`'s `c ≤ a3`).
- **Claims.** (a) `Subspace::new` is called with `a1 = message_log` (`R .x11 = regs .x11` carried into `new_okB`'s hypothesis, closed by `rv_closeT`), so `snBudget` at the call is `snBudget` at the entry (`sn_eq`). (b) `outerB` carries `set_option maxHeartbeats 250000`: the run fails at the default 200000 (deterministic timeout at `whnf`, at the theorem's end after the branches) and passes at 250000. I first moved the arithmetic into lemmas (`fits_atN`, `nx_at`, `not_out160`) and hid the `Nx` facts and `Subspace::at`'s bound in `PLift` during the branches; that moved the timeout later but did not remove it. (c) `total` hides `Fits` in `PLift` across `rv_symT` (with it visible, `rv_symT`'s closers ran out of heartbeats).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Whir/InducedWeightB.lean` -> `time 16.32 s`, rc 0; with `maxHeartbeats 250000` removed: `error: (deterministic) timeout at whnf, maximum number of heartbeats (200000)`. `lean-check.sh Rv64mc/Proof/Whir/InducedWeightB/Parts.lean` -> rc 0. `lake build Rv64mc.Table.BoolB2a3` -> `Build completed successfully (6090 jobs).`, rc 0.
- **Pre at the call site** (`sites2.py inducedWeight`: `GluedWeight::evaluate` step 12, tail call): discharged inside `GluedWeightEvaluateB.total` from its `PreB` (`Fits gwBudget` through `iwBudget_eq`, the slices' `PlacedS`; the point's `PlacedS` was closed by `rv_autoT` from its `OwnSlice`). **Post users:** none beyond no-abort (post `True`); the `within` bound is `GluedWeight::evaluate`'s.

### D3. `GluedWeight::evaluate` (89): per-variant precondition, budget by the tag

- **What.** `iwN l q` (closed form of `iwBudget` at `message_log = l`, `queries.len() = q`; `iwBudget_eq` by `rfl`), `gwBudget = if tag = -1 then 0 else iwN (a1 + 48) (a1 + 16)`, `PreB = PreT ∧ (Ood → point.len (a1 + 24) = x.len (a3)) ∧ (Queries → PlacedS queries ∧ PlacedS weights) ∧ Fits gwBudget`, `EqW` (`EqEvalB.safeB`'s shape), `total`, `preB_lower`, `within`.
- **Why.** `eq_eval` asserts equal lengths (`multilinear.rs`), so the `Ood` length equality is necessary; `induced_weight`'s `point.len ≠ message_log` is a `require` (an `Err`, not an abort), so the `Queries` arm needs only the budget and `Placed`. The layout offsets are `Gen/Layouts.lean`'s `GluedWeight` (niche tag `-1` at 0; `Ood` vector at 8: pointer 16, length 24; `Queries`: queries vector at 0 (pointer 8, length 16), weights at 24 (pointer 32, length 40), `message_log` at 48).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Whir/GluedWeightEvaluateB.lean` -> `time 10.00 s`, rc 0 (one line `/proc/<pid>/cmdline: No such file or directory`, the script's watchdog racing an exited process); `lake build Rv64mc.Table.BoolB2a3` -> `Build completed successfully (6094 jobs).`, rc 0.
- **Pre at the call site** (`sites2.py evaluate`: `VerifyWhirVerifyStackedOpeningClosure1` step 834, `whir.rs:321`, `glued_claim.weight.evaluate(&point[glued_claim.fold_start..])`): owed by closure 86's no-abort contract (T6). The `Ood` equality holds there: the `Ood` point is `read_ood(transcript, mu, ...)`'s, of `mu` elements (`whir.rs:330`), and `x` is the terminal point less the `fold_start = alphas.len()` variables folded before that level, so of the level's `mu` variables. The `Queries` slices are heap vectors built by `sample_queries` and `powers` (below `NEXT`, so `Placed`). `Fits` is the sum of `gwBudget` over the glued claims. **Post users:** none beyond no-abort.

## Not done

- **`ring_switch` (61).** Not started (time). Its parts (`err_ok`, `sam_ok`, `len_ok`, `rc_ok`, `rt_ok`, `fin_ok`, `out_ok`, `mid_ok`, `kept`) are cut at each call with continuations over `BaseM`, so each must carry a `NEXT` bound as here; and its `PreB` needs the transcript's ground state `Ground false` and `StreamPlaced` (for `grind_check`'s `PreBP` through `grindCheckW`, which every later part's bound needs), `Fits` of `samplesBudget(16) + rcBudget(8) + rtBudget`, and `Placed s`. Its callees' contracts are all there now: `BoolB1c.grindCheckW`, `samplesW`, `BoolB2a3.ringCoefficientsW` (post `PostT`), `BoolB2a2.ringTargetW`.
- **`verify_stacked_opening`'s closures 86 and 88.** Not started (time). 88 maps `StackWeight::evaluate` over the claims (`StackClaimsOk.weight`, `claimsBudget`); 86 (`VerifyWhirVerifyStackedOpeningClosure1`) calls `GluedWeight::evaluate` at step 834 and owes D3's precondition per glued claim.

## Where to look hardest

1. `RingCoefficientsB.nx_res`: the capacity bound across `reserve` by cases on room, from `ReservePost`'s `hroom` and `ReservePostB`'s disjunction; and `fits_res`'s arithmetic (`(2 (64 + 2 (8-k) n) + (8-k) n + n + 8) 16 + 7 ≤ pass n` for `k ≥ 1`).
2. `InducedWeightB.outerB`'s raised `maxHeartbeats` (D2 b).
3. `InducedWeightB.Nx`'s length word at `top - 160`: that `Subspace::at`'s `saBudget` reads `self + 16` with `self = top - 176` (`fits_at` rewrites `top - 176 + 16`), and that no call between `Subspace::new` and the queries writes it (`keep_call`'s `rd` with `not_out160`; the inner loop's callees have `out' = False`).
4. `GluedWeightEvaluateB.gwBudget`'s offsets (D3) and the call-site argument for the `Ood` length.
5. `RingCoefficientsB.specB` states the total postcondition `PostT` (stronger than batch 2's `True` posts); `fin_ok` gives it unchanged.
