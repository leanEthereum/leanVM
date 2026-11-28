# Defence: wave 8, track P3c (WHIR leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3c`. Base `bfdb15178`. Head `46ac9ad26`. Commits:

* `4524983f7` feat(formal): rv64mc StackWeight::evaluate computes its value, windowed (item 1)
* `c57d164ac` feat(formal): rv64mc WBufW, a one-word-per-element buffer through stores and callee frames (item 2, part)
* `b13350aa4` feat(formal): rv64mc Subspace::at computes its values, windowed (item 2)
* `46ac9ad26` feat(formal): rv64mc derive_config's answer in closed form (item 3, a model lemma only)

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Only new Lean files, plus `README.md` (the `Proof/` bullet and the `P8` list of the `Table/` bullet) and `notes/status.md` (rows 79 and 99, and the `ring_weight` summary bullet). `git diff bfdb15178 --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints nothing. No trusted statement, existing spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` (a Python scan of every new file for those words, and for lines over 120 characters counted in characters and for U+2013/U+2014, prints nothing). `decide +kernel` once, in `DeriveConfigW/Model.lean` (the pattern of `Model.deriveConfigRust_eq`).
* No `maxHeartbeats` anywhere.
* Every `Table` theorem (`Table/WhirP8P3c.lean`: `stackWeightEvaluateF`, `stackWeightEvaluateW`, `subspaceAtF`, `subspaceAtW`) and each new `total` (`StackWeightEvaluateW.total`, `SubspaceAtW.total`), `WBufW.push` and `DeriveConfigW.shape` pin `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`.
* Evidence, after the last edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirP8P3c Rv64mc.Proof.Whir.DeriveConfigW.Model` gives `Build completed successfully (5494 jobs).` (the Table imports every other new module). The only warnings in the log are the pre-existing `Proof/Field/Reverse.lean` / `ESumBlockT.lean` module-system notes (`grep warning final.log | grep -v 'Reverse\|ESumBlockT'` is empty). `campaign/scripts/lean-check.sh <f>` on each of the 12 new files prints only its timing (log: `scratchpad/runW8p3c/checks.log`; the slowest, `StackWeightEvaluateW/Placed.lean`, 9.3 s, 3.8 GB).

## The decision shared by items 1 and 2: functional total contracts, then `holds_abort_code`

* **What**: as tracks P3 and P3b did, for each function `FnT := ∀ ghosts, HoldsT env p i need PreF Post Out (Stop := AbortStop)` with `PreF := XT.PreT ∧` the first partial contract's `Pre`, and `Post`, `Out` the first partial contract's; proved by re-running the function's total proof with functional callees and the values added to its cut points; `specW := ∀ ghosts, HoldsW env p i need PreF Post Out` by `ofT := (h …).holds_abort_code` (P0's recipe step 2).
* **Why**: the total proofs carry every window, alignment, footprint and frame fact; the partial `Pre` is sealed (`@[irreducible] ExtraS`) so that the executor keeps it as one hypothesis, and unsealed (`extraS`) only where a callee's precondition or the post needs it.
* **Claims**: `PreF` and the post are literally `StackWeightEvaluateT.PreT ∧ StackWeight.Pre` / `StackWeight.Post`, and `SubspaceAtT.PreT ∧ Subspace.AtPre` / `Subspace.AtPost` with `Out = SretOut Layouts.Vec.byteSize` (`atSpec`'s).

## D1. Item 1: `StackWeight::evaluate` (99)

* **What**: `Proof/Whir/StackWeightEvaluateW.lean` (`PreF`, `FnT`, `specW`, `ofT`, `total`) over three variant theorems, each a `HoldsT` from `PreT ∧ ExtraS (variant) x` to `Post (variant) x`:
  * `StackWeightEvaluateW/Eq.lean` `fn_eq`: callee `EqEvalOwnT.specT … pt x` at the tail call (step 47);
  * `Ring.lean` `fn_ring`: callee `RingWeightEvaluateW.FnT … w x` at the tail call (step 28);
  * `Placed.lean` `fn_placed`: callees `EqAboveT.specT … x` (step 55), `RingWeightEvaluateW.FnT … w (x.take pl.variableCount)` (step 63), `EMulT.specT` (tail, step 77), `slice_index_fail`'s abort.
  * `total` picks the variant by `cases w`, as `StackWeightEvaluate.ok` does, then `Isa.TContract.mono` seals/unseals (`RingWeightEvaluateW.total`'s pattern).
* **Why one variant at a time**: the callees' ghosts depend on the variant (P3b's plan). Each variant's `rv_autoT` reaches the tag test's join; the paths of the other variants are refuted by the niche tag (`Eq`: `2^63`, `Ring`: `2^63 + 1`; `Placed`: the ring weight's first word is a capacity below `2^63`, `slt_ofNat`), and the join is continued by `rv_symT` in the same proof (no separate `j14`).
* **Keeps** (`StackWeightEvaluateW/Pro.lean`): `pro_keeps` (`StackWeightEvaluateT.pro_keep`: the prologue's seven stores keep every word below the heap's end or at or above `top`), `eslice_pro`, `evec_pro`, `ring_pro` (the point, a vector, a ring weight across the prologue: the weight is `Owned` by `PreT`, so below `NEXT` or at or above `top`); `eslice_keep`, `evec_keep`, `ring_keep` across a callee that keeps every word below `NEXT` and from its frame up (`eq_above`'s `keep1_2`).
* **Lengths**: `OwnSlice` in `PreT` is stated over the length word; `fn_eq`, `fn_placed` turn it into the list's length by the `SliceArgs`/`VecAt` length equations and `pt.length < 2^64` (from `EListAt`'s bound).
* **Table**: `Table/WhirP8P3c.stackWeightEvaluateF` from `WhirP8P3b.ringWeightEvaluateF`, `MultilinearT6e.eqEvalOwn`, `MultilinearT6e.eqAbove`, `FieldT.eMul`, `RuntimeT.sliceIndexFail`; hypotheses `hnext`, `hend`, the clmul table only. `stackWeightEvaluateW := ofT`. Row 99 names them; `Table/Whir.stackWeightEvaluate` (windows-free) takes the false `RingWeight.spec` and the row says it is vacuous (as the brief asks); the summary bullet on `ring_weight` names both replacements.
* **Pre conjuncts at the call site** (`python3 campaign/scripts/sites2.py evaluate`, the link field of `<verifier::StackWeight>::evaluate` in `Gen/Link/Verifier.lean`): one site, `verify_stacked_opening::{closure#1}` (`evaluate_basis`, 88) step 60, `a0 = s3` the weight, `a1 = s2`, `a2 = s1` the point. `StackWeightEvaluateT.PreT` is what `EvaluateBasisT`'s total proof discharges today (it takes `StackWeightEvaluateT.specT`). `StackWeight.Pre` (`Owned`, `StackWeightAt`, `ESlice`) is what the first contract already asks of that caller; 88 is class C with no proof, so not checked in Lean.
* **Post user**: `evaluate_basis` (88), class C; the code-map conjunct of `HoldsW` for a windowed caller's `Windows.after_frame`.

## D2. Item 2: `WBufW` and `Subspace::at` (79)

* **`Proof/Runtime/WBufW.lean`** (`EBufW`'s analogue for `WordsAt`): `get`, `store` (word `i` replaced), `push` (a store just past the end appends), `nil`, `take`, `frame`. Addresses as `toNat` hypotheses, as in `EBufW`. Used by `SubspaceAtW` (`push` in `BufV.push`, `get` for the roots and inverses, `nil` for an empty result). `store`, `take`, `frame` are not used yet (the brief asks for the analogue of `EBufW.store`; they are what the next `Vec<K>`/`Vec<usize>` in-place function needs).
* **What**: `Proof/Whir/SubspaceAtW.lean` (`MInvW`, `mid_okW`, `ExtraS`, `total_raw`, `post_of`, `PreF`, `FnT`, `specW`, `ofT`, `total`), over `SubspaceAtW/Model.lean` (`step`, `bas`: the basis after `j` steps; `bas_succ`, `length_at`, `elt_eq`, `take_succ`; `step_bits`: `base_mul(root, basis) ^ reduce(spread(basis))` is the next basis's word; `push_bits`), `Loop.lean` (`BufV`, `BufV.call`, `BufV.push`, `inv_bounds`, `LInvW`, `FinInvW`, `loopW`), `Fin.lean` (`PostF`, `fin_okW`).
* **Invariants** (each the old one `∧` values): after the allocation, `x` in `s1` and `roots`, `inverses` (at the pointers the `Subspace` held at the entry) as `WordsAt`; at the loop's head with `j = x23` pushed, `s1 = bas roots x j` and `BufV`: the result's buffer (header slot `top - 112`) holding `kWords ((s.at x).take j)`, `roots` and `inverses` kept; at the exit the buffer holding `kWords (s.at x)`. The cut points, measures and `Inv`/`LInv`/`FinInv`/`MInv` are `SubspaceAtT`'s, unchanged and reused.
* **Why `roots` and `inverses` are carried explicitly, not read through `Inv`'s `Frame`**: `Inv`'s frame is relative to the entry with `out` the result's slot, and `AtPre` does not say the slot is apart from the two buffers. The slot is written only at the exit, after the last read, so the buffers are kept step by step (callee frames below `NEXT`, the push's stores into the fresh buffer and the frame).
* **Return** (`fin_okW`): `fin_ok`'s steps; the buffer is kept by the header's three stores into the slot (fresh, so at or above the entry's `NEXT` when not empty, while the slot is `Owned` at the entry). `post_of`: `PostT` (header `VecT`, length the zip's, buffer fresh) and the words give `FreshVecW` of `kWords (s.at (BF64.ofBitVec (regs .x12)))`, the lengths of `roots`/`inverses` read from `AtPre`'s `VecAt`.
* **Table**: `Table/WhirP8P3c.subspaceAtF` (callees `FieldT.baseMul`, `FieldT.spread`, `FieldT.reduce`, `RuntimeT.alloc`, `RuntimeT.handleError`; hypotheses `hnext`, `hend`, clmul table), `subspaceAtW := ofT`. Row 79 is now A; the first `atSpec` stays unproved.
* **Pre conjuncts at the call sites** (`python3 campaign/scripts/sites2.py "«at»"`): `induced_weight` (97) step 54 (`a0 = sp + 0x60`, `a1 = sp + 0x30`, `a2` loaded through `a1`), `verify_whir`'s closure 1 (74) steps 392 (`a0 = sp + 0x210`, `a1 = sp + 0x140`) and 743 (`a0 = sp + 0x1e8`, `a1 = sp + 0x140`). `SubspaceAtT.PreT` is what `InducedWeightT` and `VerifyWhirT` discharge today (both take `SubspaceAtT.specT`). `AtPre` (`Owned` slot, `SubspaceAt`) is the first contract's; both callers are class C, so not checked in Lean.
* **Post users**: `induced_weight` (the inverse-weighted basis), `verify_whir`'s query loop.

## D3. Item 3, a piece: `DeriveConfigW.shape`

* **What**: `Proof/Whir/DeriveConfigW/Model.lean`: wherever `Model.deriveConfigRust logN r = some c`, `c.folds = 6 :: replicate ((logN - 12)/4 + 1) 4`, `c.logInvRates = [r + 3k | k < (logN - 12)/4 + 2]`, `2 ≤ logN - c.folds.sum ≤ 5`, `c.folds.length ≤ 6`, and the size and rate admissible. `Admissible` from `whirQueriesRust_none`; the rest by `decide +kernel` over the admissible window, as `deriveConfigRust_eq` does.
* **Why**: the template's loop (steps 76 to 105) reads back the last rate and fold it pushed (`x23 = rates[j+1] + folds[j+1] - 1`), so a functional proof's invariant must hold the vectors' contents in closed form; and `MainSpecB` (scope-mainspecB, line 67 and table T6) needs `mu ∈ [2,5]` at the last level and at most six levels from `derive_config`'s output.
* **Claims**: no contract of `derive_config` is stated or proved; row 75 stays C.

## Not done

* **`derive_config` (75)**, not attempted for budget. Obstacles, in the order they would be met:
  1. `RawVec<usize>::grow_one` (steps 55, 65, 92, 104) moves the buffers: its functional total contract `GrowOneSpecT` gives the copied contents byte by byte (`Grown`), so a `WBufW.of_copy` (bytes to aligned words, `EBufW.of_copy`'s analogue) is needed.
  2. Every part of `DeriveConfigT` (`total`, `g0_ok`, `e2_ok`, `e3_ok`, `head_ok`, `a_ok`, `b_ok`, `loop`, `exit`, `ret_ok`) must carry both vectors' contents (`Hd ∧ WordsAt …`, prefixes of `foldsOf`/`ratesOf`), across `Hd.grown`, `Hd.heap`, `Hd.stk`.
  3. `exit` must give `ConfigResultAt … (deriveConfigRust …)` from `QueriesOk`, the count check and `shape`.
  Post to state, so that both campaigns use it: `FnT := HoldsT (PreT) (fun regs m r' m' => PostT env regs m r' m' ∧ DeriveConfig.Post env regs m r' m') (SretOut …) (Stop := AbortStop)`: the exact answer for `MainSpec`, and with `shape`, the bounds `MainSpecB` needs.

## Where to look hardest

* `StackWeightEvaluateW/Placed.lean`: the ring weight and the point read by `RingWeight::evaluate` after `eq_above`'s frame (`ring_keep`, `eslice_keep` from `keep1_2`, over `NEXT` of the prologue's memory `hn`), and `hle` (`variables ≤ x.length` from the `ltu` test) before `x.take`.
* `SubspaceAtW/Loop.lean` `BufV.push`: the push's word is stored at `q + off` with `q` the header's pointer read through the first `base_mul`'s frame (`keep1_1`), and the sources lie below `q` (`hfr'`: the buffer is at or above the entry's `NEXT`).
* `SubspaceAtW/Model.step_bits`: the code's `x9' = base_mul(root, basis) ^ reduce(hi ++ lo of spread(basis))` against `Model.subspaceAtLoop`'s `kSquareK basis + root * basis` (`xor_comm`, `append_hi_lo`).
* `SubspaceAtW.post_of`: the capacity's two cases for `FreshVecW`'s `Fresh` (`BufT` and `PostT`'s third conjunct).
* `DeriveConfigW.shape` is evaluation over 155 cases; its value is only in what it states.

## Coordinator note (merge)

Review R1-1: `fold ≤ 2^mu` follows from `shape`'s closed form and `mu ≥ 2`; a corollary is owed by `derive_config`'s proof. R1-2: the callers of 99 and 79 (88, 97, 74) are class C, so their preconditions are argued, not yet discharged in Lean.
