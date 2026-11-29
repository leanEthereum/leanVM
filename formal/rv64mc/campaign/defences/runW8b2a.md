# Defence: wave 8, track B2a (MainSpecB: WHIR and ring switch), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b2a`.
- Base `ccfe355ab`. Head `eff244689` (batch 1 ended at `8700cfad6`; round 2 and batch 2 below).
- Commits (oldest first):
  - `6039c610b` feat(formal): rv64mc's derive_config with no abort under a heap budget, with its value
  - `bf02c686c` feat(formal): rv64mc's sample_queries with no abort, leaving no ground challenge
  - `830b868aa` feat(formal): rv64mc's subspace_roots with no abort under a heap budget
  - `c323a9ea9` feat(formal): rv64mc's Subspace::new with no abort under a heap budget
  - `6a7b63df2` feat(formal): rv64mc's Subspace::at with no abort under a heap budget
  - `f552b61fc` feat(formal): rv64mc's novel_eval with no abort under a heap budget
  - `04095e078` feat(formal): rv64mc's ext_row with no abort under a heap budget
  - `8700cfad6` feat(formal): rv64mc's ring_weight and RingWeight::evaluate with no abort

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no abort (B0's recipe: `HoldsT` with no stop, `Fits env B` where the function allocates, `Placed` for heap inputs, a `preB_lower`, a `within` corollary), each at the image in `Table/BoolB2a.lean` over every `env` whose open hypotheses do not read the heap's end:

| idx | function | proof | budget | `Table` theorems |
| --- | --- | --- | --- | --- |
| 75 | `derive_config` | `Proof/Whir/DeriveConfigB.total` (parts `DeriveConfigB/Parts`) | `dcBudget = 7230` | `deriveConfigB/W`; with its value `deriveConfigBF/BFW` |
| 77 | `sample_queries` | `Proof/Whir/SampleQueriesB.total` | `sqBudget = 8 count + 7` | `sampleQueriesB/W` |
| 126 | `subspace_roots` | `Proof/Whir/SubspaceRootsB.total` (parts `SubspaceRootsB/Parts`) | `srBudget = 32 log_n + 101 + 100 (log_n + 1)^2` | `subspaceRootsB/W` |
| 76 | `Subspace::new` | `Proof/Whir/SubspaceNewB.total` | `snBudget = srBudget + 32 (log_n + 1) + 78` | `subspaceNewB/W` |
| 79 | `Subspace::at` | `Proof/Whir/SubspaceAtB.total` | `saBudget = 8 roots.len() + 7` | `subspaceAtB/W` |
| 80 | `novel_eval` | `Proof/Whir/NovelEvalB.total` | `neBudget = 400 a1 + 160 a3 + 16` | `novelEvalB/W` |
| 82 | `ext_row` | `Proof/Whir/ExtRowB.total` | `erBudget = 64 (len / 2) + 142` | `extRowB/W` |
| 103 | `ring_weight` | `Proof/Whir/RingWeightB.total` | `rwBudget = 16 len(r) + 7` | `ringWeightB/W` |
| 100 | `RingWeight::evaluate` | `Proof/Whir/RingWeightEvaluateB.total` | `rweBudget` (the point's copy) | `ringWeightEvaluateB/W` |
| (leaves) | `whir_queries`, `memmove` (228), `spread`, `reduce`: heap use only | their total contracts, `within`, budget 0 | 0 | `whirQueriesW`, `memmoveW`, `spreadW`, `reduceW` |

Rows added to `notes/total-status.md`'s "No-abort contracts" table (height, instructions and partial class copied from the total table) and to `README.md`'s `Proof/` bullet (B suffix list) and `Table/` list.

## Decisions

### D1. `derive_config` (75): quadratic `NEXT` bound in the vectors' lengths, constant budget

- **What.** `DeriveConfigB/Parts.lean`: `bL n = 30 + 200 n^2` (both vectors of length `n`), `bA n = 30 + 100 n^2 + 100 (n+1)^2` (`log_inv_rates` grown to room for its next element); `Nx env m b M` (`NEXT ≤ NEXT₀ + b`); restated `head_okB`, `a_okB`, `b_okB`, `loopB` (invariant `LInvB = LInv ∧ Nx (bL (c - k + 1))`), `e2_okB`, `e3_okB`, `g0_okB`; arithmetic lemmas `fit_r`, `nx_r`, `fit_f`, `nx_f`, `bL_le_bA`, `bA_le_bL`. `DeriveConfigB.lean`: `PreB = PreT ∧ Fits dcBudget`, `c_le` (passes after the first `≤ 4`), `total`, `preB_lower`, `within`; `SpecBF` (post `DeriveConfigW.PostW`: `PostT ∧ DeriveConfig.Post`, i.e. `Model.deriveConfigRust`'s answer), `combine` (by `HoldsT.of_holds_lower` from `WhirP8P3d.deriveConfigF` at `e₀` with `hend`), `withinF`.
- **Why.** `grow_one` is called only when `len = cap` (the branch before each call compares them), so its budget `(3 cap + 9) 8 + 7` is `24 n + 79` at length `n` and no capacity bound is needed; `100 ((n+1)^2 - n^2) = 200 n + 100` covers it. `whir_queries` answering gives `16 ≤ log_n ≤ 30` (`DeriveConfigW.adm`), so at most four loop passes and six elements: `bL 6 = 7230` bounds everything, so the budget is a constant, which is what closure 74 can check. The shape facts the brief names (`mu ∈ [2,5]` at the last level, last fold `4 ≤ 2^mu`, at most six levels) are facts of the Model (`DeriveConfigW.shape`, `last_fold_le`) applied to `SpecBF`'s value; I did not restate them.
- **Claims.** (a) The `Err(WhirShape)` path writes the slot before any allocation; the abort paths (`alloc`, the null check's `panic_nounwind_fmt`, `grow_one`) are closed by `rv_autoT` against `AllocSpecB`'s post and `GrowB` (no stop). (b) `g0_okB` takes `M.getMem (top - 168) = 1` as an extra hypothesis (the first `grow_one` is unconditional, `G0Inv`'s `Hd` only says `1 ≤ cap`); `total` discharges it with `rv_closeT` (the header was just stored as `1`).
- **Evidence.** `campaign/scripts/lean-slot.sh --timeout 2400 lake build Rv64mc.Table.BoolB2a` (last run) -> `Build completed successfully (5710 jobs).`, rc 0, no warning from these modules; `#guard_msgs` on `DeriveConfigB.total`, `combine`, and the five `Table` theorems.
- **Pre at the call site** (`sites2.py deriveConfig`: closure 74, step 22, slot `sp + 0x140`): `PreT` as for the total contract (met by `VerifyWhirT.ent_ok`); `Fits dcBudget` is closure 74's budget (T6's next batch). **Post users:** closure 74 reads the folds and rates (`SpecBF`'s value) and the queries (`PostT.QueriesOk`).

### D2. `sample_queries` (77): no ground challenge in, none out

- **What.** `PreB = NextScalarB.PreB ∧ Fits sqBudget` (so `Ground m x11 false` in), `PostB = PostT ∧ Gr` (`Gr T M := M.getMem T = 0`, `TranscriptOkB.Ground _ _ false`); `PreBP` adds `StreamPlaced` for `within`. Restated `call_okB` (`Sponge::sample` through `SampleB.specB`), `loopB` (invariant `LInv ∧ Gr`), `fin_okB`, `ret_okB`, `keptB`; lemmas `gr_store` (a store into the frame or the fresh heap keeps the ground word of an owned transcript), `gr_sret`, `gr_err`, `ovf_ok`.
- **Why.** The caller's next transcript reads (`next_scalar`'s `NextScalarB.PreB`) need no ground challenge waiting, and `sample_queries` writes the sponge (its `Out`), so the frame alone cannot carry `Ground` across it; `SampleB` leaves `Ground false`, and the pushes and result stores do not touch the transcript's first word. `Fits` bounds `8 count + 7 ≤ heapEnd ≤ 0x78000000`, so `count < 2^32` and the capacity's overflow check passes (`ovf_ok`), refuting the `handle_error` path.
- **Claims.** `Gr` holds at every return: the `Err(NotPowerOfTwo)` path (two slot stores, `gr_err`, through the prologue's frame stores, `pro_gr`), `count = 0` (no `sample`, entry's `Ground`), and every pass (`SampleB` then pushes).
- **Pre at the call sites** (steps 324 and 693 of closure 74): `NextScalarT.PreT` as for the total contract (`VerifyWhirT.sq_ok`, `f3_ok`); `Ground false` and `Fits` are closure 74's (T6). **Post users:** closure 74's `merkle` (its `PreT` from `PostT`) and its later transcript reads (`Gr`).

### D3. `subspace_roots` (126): `NEXT` bounded by `roots`' length through every part

- **What.** `SubspaceRootsB/Parts.lean`: `rlen top M` (`roots`' length word at `top - 136`), `NxR env m top A M` (`NEXT ≤ NEXT₀ + A + 100 l^2`), `NxP` (`... + 100 (l+1)^2`, once `roots` has room), `srTotal`, `GrowB`, `MoveB` (`memmove` with `NEXT` kept, destination `Placed`), `ZeroB` (a field leaf keeping `NEXT`); restated `pushB` (`NxP` to `NxR` with `roots` one longer), `remB` (`grow_one` under `Fits` when full: `cap = l ≤ log_n`), `innerB`, `outerB`, `fillB` (invariants `X ∧ NxR`). `SubspaceRootsB.lean`: `srA = 32 log_n + 101` (`roots = [1]`'s `15`, the layer's `8 log_n + 7`, `reserve(log_n)`'s stated `24 log_n + 71` plus slack 8), `srBudget = srTotal (srA regs) regs`, `midB` (reserve with its heap use; entry bound `NEXT ≤ NEXT₀ + 8 log_n + 30`), `total`, `ovf_ok`, `preB_lower`, `within`. `fin_ok` reused.
- **Why.** Same quadratic trick as D1 (`grow_one` only on a full `roots`). The bound is stated on the memory word so that every part's invariant gets it by one extra conjunct, and the rewrites the T proof already does for `roots`' length (`rd`, `rd1..4`) carry it.
- **Claims.** (a) `Fits` gives `log_n < 2^32` (via `srA ≤ heapEnd ≤ 0x78000000`), so the size check passes (`ovf_ok`); `alloc`'s null checks are closed by `rv_symT`. (b) In `midB` the `VecT` and bound conjuncts of `ReservePreB` were closed by `rv_symT` itself; only `Fits` is a manual goal.
- **Pre at the call site** (`sites2.py subspaceRoots`: `Subspace::new` step 11, slot `sp + 8`): `PreT` as for the total contract; `Fits srBudget` from `snBudget` (D4). **Post users:** `Subspace::new` (`PostT`'s `VecT` and length; the heap use for its own accounting).

### D4. `Subspace::new` (76) and `Subspace::at` (79): only the allocating parts restated

- **What.** `SubspaceNewB`: `snBudget = srBudget + 32 n + 78` (`n = log_n + 1`: the inverses' block `8 n + 7`, `reserve(n)`'s stated `24 n + 71`), `midB` (entry bound `NEXT ≤ NEXT₀ + srBudget`), `total` (over `subspaceRootsW`'s heap use); `SubspaceNewT.loop` and `fin_ok` reused (they allocate nothing and their continuations need no bound). `SubspaceAtB`: `saBudget = 8 roots.len() + 7`, only `total` restated (`mid_ok`, `loop`, `fin_ok` reused); `preB_lower` lowers the `Subspace`'s two `VecT`s through `VecT.lower` with `Placed` from `Owned`.
- **Claims.** The size-check abort in `midB` is refuted by `Fits` (`SubspaceRootsB.ovf_ok`); in `SubspaceAtB` it is refuted by `rv_symT` (the roots' `VecT` capacity bound).
- **Call sites.** Both are called by closure 74 and by `induced_weight` (`Gen/Link/Verifier/Whir.lean` lines 56, 62, 688, 689); their `Fits` is the caller's (T6). **Post users:** `induced_weight` and closure 74 read the vectors (`PostT`).

### D5. `novel_eval` (80): `novel_basis`' budget, both slices `Placed`

- **What.** `PreB = PreT ∧ a1 ≤ 2^a3 ∧ Fits neBudget ∧ Placed what ∧ Placed coefficients`, `neBudget` = `NovelBasisB.nbBudget` at the callee's registers (`count = a1`, `len(what) = a3`). `total` is `NovelEvalT`'s script verbatim over `BoolB1a.novelBasisW`: `rv_autoT` discharged `NovelBasisB.PreB`'s three extra conjuncts by itself.
- **Pre at the call sites** (steps 400 and 749 of closure 74): `count ≤ 2^len(what)` is the brief's tightness fact (`novel_basis`' bound; at WHIR's last level `fold ≤ 2^mu`, D1's `last_fold_le`); owed by closure 74 (T6).

### D6. `ext_row` (82): the block's capacity pinned for `reserve`'s budget

- **What.** `erBudget = 64 h + 142`, `h = len / 2` (block `16 h + 7`, `reserve(h)`'s stated `48 h + 135`). `res_okB` takes `M.getMem (top - 64) = h` (the header's capacity) besides `RInv`, because `ExtRowT.Hdr` only says `h ≤ cap` and `reserveBudget` grows with the capacity; `total` discharges it with `rv_closeT` (the header was just stored).
- **Pre at the call sites** (closure 74 step 423; its `Closure0` step 16): `PreT` as for the total contract, `Fits` the caller's.

### D7. `ring_weight` (103) and `RingWeight::evaluate` (100): the lengths' `assert_eq!` refuted by the precondition

- **What.** `RingWeightB.PreB = PreT ∧ a1 = a3 ∧ Fits rwBudget ∧ Placed r_prime ∧ Placed coefficients`. `total` is `RingWeightT`'s with: the `assert_eq!` path closed by `hc rfl`, `alloc`'s `Fits`, and the thirteen saved slots in the copy branch read through `memcpy`'s frame by hand (`keep4_1`, with `not_dwords`: a stack word is none of a copy's dwords into the heap). `RingWeightEvaluateB`: `PreB = PreT ∧ self.point.len = r_prime.len ∧ Fits rweBudget ∧ Placed r_prime ∧ Placed self`; `total_raw` over an irreducible `Extra` (the four facts `ring_weight`'s `PreB` adds), `total` derives the coefficients' `Placed` from their live buffer.
- **Why.** `Model.ringWeightRust` is `none` exactly when the lengths differ: the abort is real on such inputs, so the precondition is necessary. In B the symbolic run rewrites `a1` to `a3` after the compare, so `RingWeightT`'s closer no longer finds the slots through `memcpy` on its own (it did in T); the manual chain is twelve lines. `Extra` is irreducible because `rv_autoT` timed out (200000 heartbeats at `whnf`) trying to close those facts with the plain precondition.
- **Claims.** (a) `RingWeightB.total` carries `set_option linter.unusedTactic false in`: `all_goals try (rw [hpre_9]; done)` closes the PInv goals that mention `a1` where the run wrote `a3`; the linter flags `done` because `rw` closes those goals itself. (b) Tried and rejected: `exact hpre_9.symm`-style closes (deep recursion unifying against large goals); `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]` for the slot inequality (kernel deep recursion, 11 GB); the `rw` form is used instead.
- **Pre at the call sites** (`sites2.py ringWeight`: `RingWeight::evaluate` step 9, tail call): discharged inside `RingWeightEvaluateB` from its `PreB`. `RingWeight::evaluate` is called only by `StackWeight::evaluate` (its `Ring` arm, a tail call at step 28, and its `PlacedRing` arm); the length equality is what scope-mainspecB calls `StackClaimsOk` (every stacked claim's point has length `stack_log`).

## Not done

- **`StackWeight::evaluate` (99)**: not started. Its three variants need three different callee preconditions: `eq_eval`'s equal lengths (`EqEvalB`), `eq_above`'s window within the point and `Fits` (`EqAboveB`, stated over a value `pt : List E`, so the caller must name the point's value), the prefix check's `len ≤ x.len` (`slice_index_fail`), and `RingWeightEvaluateB`'s length equality and `Fits` for both the `Ring` and the `Placed` variant. Its `PreB` is a per-variant conjunction keyed on the niche tag; this is the representation predicate `StackClaimsOk` of scope-mainspecB section 2.3, which needs a design decision (state it per weight here, or as a predicate over the claims vector consumed in closure 74).
- **`ring_coefficients` (133), `ring_target` (134), `induced_weight` (97), `GluedWeight::evaluate` (89)**: not started (budget). `GluedWeight::evaluate` dispatches to `StackWeight::evaluate`, so it waits on the item above; `induced_weight` can now use `subspaceNewW`/`subspaceAtW`.

## Where to look hardest

1. `RingWeightB.total`'s copy branch: the manual `keep4_1` chain for the saved slots, and the `linter.unusedTactic` option (D7). Check that `all_goals try (rw [hpre_9]; done)` cannot leave a goal half-rewritten (it is inside `try`, so a failure reverts).
2. `DeriveConfigB.Parts` arithmetic (`fit_r`, `fit_f`, `nx_r`, `nx_f`) and that `hc4 : c.toNat ≤ 4` really gives `j + 2 ≤ 5` at every grow (`c = j + 1 + k`).
3. `SubspaceRootsB.Parts.remB`: the grow branch's `Fits` uses `cap = l` from the branch condition at the pre-`memmove` memory (`r464`, `r480` move it across `memmove`), and `l ≤ log_n` from `RInv`'s `l + k = log_n + 1, k ≥ 1`.
4. `SampleQueriesB`: that `Gr` is established on every return path (`fin_okB`, `ret_okB` for `Err`, `count = 0`), and `gr_store`'s side conditions (`stackLimit ≤ top`, `NEXT ≤ heapEnd`).
5. `ExtRowB.res_okB`'s and `SubspaceNewB.midB`'s extra hypotheses (`cap = h`; `NEXT ≤ NEXT₀ + srBudget`): each discharged at its single call in `total`.
6. The budgets charge `reserve`'s *stated* budget (`ReserveB.reserveBudget`, `(2 cap + len + add + 8) size + 7`) even where the room is already there; that is what `ReserveSpecBW` promises, not what the code uses.

## Round 2

- **R2a-1 (fixed).** `SampleQueriesB.PreB` is now `NextScalarT.PreT ∧ Fits sqBudget`: the ground conjunct is gone, since both call sites (`whir.rs:298-299`, `332-333`) run `grind_check(17)` first and leave a ground challenge waiting, and `SampleB.specB` needs only `PreT`. The postcondition's ground fact is `GrOk regs m' := count ≠ 0 → slot ≠ Err → Gr (a1) m'`. `fin_okB` takes `count ≠ 0 → Gr` (the loop gives `Gr` after its first `sample`, the `count = 0` exit gives it vacuously from `hc`); `ret_okB` takes `GrOk` (the `Err(NotPowerOfTwo)` path proves `slot ≠ Err` false by reading the stored `-1`); `pro_gr` and `gr_err`'s use removed; `preBP_lower` rewritten without `NextScalarB.preBP_lower` (its precondition had the ground conjunct). `config.queries[level] ≥ 1` for the caller comes from `deriveConfigBF`'s value.
- **R2a-2 (kept).** The scoped `linter.unusedTactic` option stays (the review accepts it).
- **R2a-3 (fixed).** The defence's D7 no longer names `table_sumcheck` 420 (that call is `Form::evaluate` 146).
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Whir/SampleQueriesB.lean` -> no message; `lean-slot.sh --timeout 2400 lake build Rv64mc.Table.BoolB2a` -> `Build completed successfully (5710 jobs).`, rc 0.

## Batch 2

Commits: `4b5896a58` (round 2, above), `dd27d6686` (99, `StackClaimsOkB`), `eff244689` (134). Table theorems in the new `Table/BoolB2a2.lean`.

### B2-1. `WeightOk` and `StackClaimsOk` (`Proof/Whir/StackClaimsOkB.lean`)

- **What.** `WeightOk n a M`, the `StackWeight` at `a` against an opening point of `n` variables, keyed on the niche word at `a` (`Gen/Layouts.lean` `StackWeight`, `RingWeight`, `Placement`): `2^63` (`Eq`, point `Vec` at `a + 8`): `len(a + 24) = n`; `2^63 + 1` (`Ring`, `RingWeight` at `a + 8`): `len(a + 24) = n`; otherwise (`PlacedRing`, `RingWeight` at `a`, `Placement` at `a + 48`): `variables(a + 48) ≤ n ∧ len(a + 16) = variables`. `wBudget n = 80 n + 167` (per weight, uniform in the variant: `eq_above`'s `64 n + 160` and the copy `16 variables + 7 ≤ 16 n + 7`). `StackClaimsOk n ptr len M := ∀ i < len, WeightOk n (ptr + 80 i) M` (`StackClaim` is 80 bytes), `claimsBudget n len = len · wBudget n`, `StackClaimsOk.weight`.
- **Why.** As the review recommends: per weight, so 99 is local and the vector predicate is a `∀` consumed element by element by closure 86/88. The buffers need no extra conjunct: `StackWeightEvaluateT.PreT`'s `VecT`s are live (below `NEXT`) and the `Eq` point is `OwnSlice`, both `Placed`; the weight header is `Owned` (`preB_lower` derives `Placed` from it).
- **Not yet stated.** Who establishes `StackClaimsOk`: the builders (`walk`, `ColumnClaim::on_stack`) at each push, from `LayoutOk` and `verify_keccak`'s point lengths (the review's plan); that is T8/T9's.

### B2-2. `StackWeight::evaluate` (99)

- **What.** `StackWeightEvaluateB`: `EqAboveSafeB` and `eqAboveSafeB` (`eq_above`'s no-abort safety, from `EqAboveB.specB` at the point's bytes, as `EqAboveSafeT.eqAboveSafe` does for the total one; window `a0 ≤ a3`, `Fits eqAboveBudget`), `PreB = PreT ∧ WeightOk (x.len) self ∧ Fits (wBudget (x.len))`, `JOk` (`WeightOk`'s `Ring`/`PlacedRing` parts at the join, keyed on `a1`), `j14B` (`j14` with `RingWeightEvaluateB`, `EqAboveSafeB`, `NEXT ≤ NEXT₀` at the join), `total`, `preB_lower`, `within`. Table: `BoolB2a2.eqAboveSafeW` (`within` over `BoolB1bI.eqAboveB`), `stackWeightEvaluateB/W`.
- **Claims.** (a) The prefix check's `slice_index_fail` is refuted from `variables ≤ x.len`. (b) `eq_eval` needs `x13 = x11` (both lengths), from `WeightOk`'s `Eq` part read through the prologue's stores (`hkp`, `pro_keep`). (c) In `PlacedRing`, `RingWeight::evaluate`'s length equality reads `self + 16` through `eq_above`'s frame (`keep1_2`, the weight `Owned`), and its `Fits` takes `eq_above`'s heap use (`hret1_16`) plus `16 variables + 7 ≤ 80 n + 167 - (64 n + 160)`.
- **Callers.** Closure 86/88 of `verify_stacked_opening` (`weight.evaluate(point)`), and `GluedWeight` does not call it (correction below): `WeightOk` per claim from `StackClaimsOk`, `Fits` from `claimsBudget`.

### B2-3. `ring_target` (134)

- **What.** `RingTargetB`: `rtBudget = 64 s.len + 142` (`images`' `16 s.len + 7`, `reserve(s.len)`'s stated `48 s.len + 135`), `PreB = PreT ∧ Fits ∧ Placed s ∧ Placed f`, only `total` restated (`psi`, `fstart`, `fpass` reused: their callees are the safety contracts with no stop), `preB_lower`, `within`. Table: `BoolB2a2.ringTargetB/W`.
- **Evidence (batch 2).** `campaign/scripts/lean-slot.sh --timeout 2400 lake build Rv64mc.Table.BoolB2a2` -> `Build completed successfully (5872 jobs).`, rc 0, no warning from these modules; `#guard_msgs` on each `total` and each `BoolB2a2` theorem.

### Not done (batch 2)

- **`ring_coefficients` (133).** Not started (time). Unlike 134 its allocating call, `reserve(g.len)`, is inside the eight-pass outer loop, whose continuations are the `prods` and `frobs` loops; so `outer`, `prods` and `frobs` must be restated with a `NEXT` bound and a capacity bound (`cap ≤ max(64, 2 len)`, needing `reserve` to grow only when `len + add > cap`, to be checked against `ReservePostB`/`ReservePost`), as D3 did for `subspace_roots`. Budget about `1031 + 16 g + 8 ((2 (64 + 16 g) + 9 g + 8) 16 + 7)`.
- **`induced_weight` (97).** Not started (time). `Subspace::at` allocates once per query inside the outer loop, and the inner loop returns to it, so `outer`, `inner_a`, `inner_b`, `inner` must carry `NEXT ≤ NEXT₀ + snBudget + (queries done) (8 (log_n + 1) + 7)`, and `Frm` must also carry `roots.len = log_n + 1` (from `Subspace::new`'s `PostT`) for `Subspace::at`'s `Fits`.
- **`GluedWeight::evaluate` (89).** Waits on 97. **Correction:** it dispatches to `induced_weight` (`Queries`) and `eq_eval` (`Ood`), not to `StackWeight::evaluate` as batch 1's "Not done" said.
