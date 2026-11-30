# Defence: wave 8, track B2c (MainSpecB: the bus), batch 2

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b2c2`.
- Base `6c464373f`. Head `b04753522`. Diff `6c464373f..b04753522` (before review R1: `9245107b1`).
- Commits:
  - `15ddc579f` feat(formal): rv64mc's Form::evaluate with no ghost, and the monomial-index glue for table_sumcheck
  - `b04753522` feat(formal): rv64mc's verify_gkr_grand_products with no abort (152)

Paths are relative to `formal/rv64mc/`. After review R1 the two commits were rebuilt (`git reset --soft` to the base, then two commits): the 146 row and README entry now sit in the first commit, and the R1 fixes are squashed into the second. Parts were written by sub-agents against interfaces I fixed (`GkrB/Defs.lean`, `GkrB/Fin.lean`, the part statements). I wrote `Defs`, `Fin`, `Tail`, `GkrB.lean`, the `Table` theorems for 152 and the docs. The commit order puts item 2 first; its ledger row and README entry are in the second commit.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 152 | `verify_gkr_grand_products` | no abort under `PreB`, `PostB` | `Proof/Bus/GkrB` (`totalB`, `lp_loopB`, `preB_lower`), parts `GkrB/Defs`, `Fin`, `Entry`, `Head`, `Children`, `Products`, `ProductsLoop`, `Values`, `ValuesLoop`, `Tail`; `Table/BoolB2c2.verifyGkrB`, `verifyGkrW` |
| 171 | the children's `GenericShunt::next` over `next_scalars` | second no-abort contract with the vector's length bounded | `Proof/Bus/ShuntScalarsBL` (`specBL`, `totalBL`); `Table/BoolB2c2.shuntScalarsBL`, `shuntScalarsWL` |
| 146 | `Form::evaluate` | no-abort contract with no ghost | `Proof/Layout/FormEvaluateBG` (`PreG`, `SpecG`, `specG_of`, `preG_lower`); `Table/BoolB2c2F.formEvaluateG`, `formEvaluateGW` |
| (54 glue) | | memory form to `IdxOk`, `FormIdxOk` kept by `add_scaled`/`constant`/the side fold, lifted over `FormsAt`, of every `buildLayoutRust` layout | `Proof/Layout/FormIdxGlue` |
| 54 | `table_sumcheck` | not done | see Not done |

`git diff --stat 6c464373f..HEAD`: 16 new Lean files (4857 lines at `9245107b1`; `ent_okB` removed in R1), `README.md` (`Proof/` bullet, `Table/` list), `notes/total-status.md` (three rows appended at the end of "No-abort contracts": 171, 152, 146). No existing file other than these two docs changed; no existing statement changed.

## Decisions

### D1. 152's `PreB`, `PostB`, budget

- **What.** `PreB := GkrT.PreT ∧ Ground m T false ∧ StreamPlaced env m T ∧ Fits env gkBudget`, `gkBudget = gk depth = 55 + depth * pL depth`, `pL d = c6 d + bCc d = 3585 d + 731471` (`c_vals`). `PostB := GkrT.PostT ∧ PostX`, `PostX regs m' := m'[a0] ≠ Err → Ground m' T false ∧ len(m'[a0 + 16]) = depth`.
- **Why.** The calls of one layer at a point of `ℓ ≤ depth` elements: `from_iter` `96 ℓ + 224`; `sumcheck` `ℓ` rounds of count `3` or `5`, `16 ℓ + 7 + ℓ · srpS 5` (`srpS 5 = 3329 ≥ srpS 3`, `srpS_le` by `decide`); at most four shunt calls, each `nsBudget(count ≤ 4) ≤ 1443` (`ss_le`); `alloc(96)`; `alloc(16k) ≤ 55`; `reserve(k) ≤ 279`; `samples(step ≤ 2) ≤ 288`; at most four `multilinear_eval` shunt calls, each `≤ 64 · 4 + 160 + scaledBudget · 2` (child length `≤ 4` from `ChLen`, point `≤ 2`); `alloc(64)`; `concat` `144 (step + ℓ) + 544`. Plus `alloc(48)` at the entry. `ℓ = depth - layer ≤ depth`, and at most `depth` layers.
- **`depth < 64` dropped** from the plan's `PreB`: nothing in the proof needs it (`Fits` bounds `depth` already).
- **Satisfiable** (coordinator's rule): `Defs.gk_lt : d < 64 → gk d < 2^30` (`gk 63 = 60311593`), below `heapEnd - heapStart = 0x58000000`. 48 checks `push_layout.depth < 64` before the call (`bus.rs:138`).
- **Loop invariant.** The head carries `NEXT + layer · pL depth ≤ heapEnd` (`HInvB`); a layer's parts carry `LX`: `NEXT ≤ N0 + c` from the head's `N0 = NEXT`, with `N0 + layer · pL ≤ heapEnd` kept constant; `lx_fit` gives `N0 + pL ≤ heapEnd` (`layer ≠ 0`), `lx_next` the next head's room (`layer' + 1 ≤ layer`). The products `l · pL` stay atoms for `omega`; the two nonlinear steps are `head_fit`, `lx_next` (by `Nat.mul_le_mul_right`).

### D2. The tag is `0` throughout

- Both grinds are of `0` bits: `grinding_bits(2)` and `grinding_bits(step << last)` with numerator `≤ 8` (`gb_small`, through `Model.grindingBitsRust_eq`). So `GrindCheckB.PostB` gives `Ground false` back, `SampleB`, `SumcheckB` (on `Ok`), `ShuntScalarsB`, `SamplesB` (count `≠ 0`) give it, and non-transcript calls keep it (the transcript below `NEXT` at entry or above `top`, `GkrT.tr_low`). `LX` and `HInvB` carry it; also the combiner's bits `0` at `sp + 0x38` and in `x11` at the head (the tail reloads `x11` from that slot).

### D3. Finding: the children's lengths need a second shunt contract (171)

- `multilinear_eval`'s shunt budget (`ShuntEvalB.shBudget`) reads the current child's length; `GkrT`'s `ChOk` and `ShuntScalarsB.PostB` bound nothing. The plan ("every callee has a no-abort contract") missed this.
- Fix: `ShuntScalarsBL.specBL`, `PreB` unchanged (so `ShuntScalarsB.preB_lower` serves), `PostBL := PostB ∧ LenOkS` (unless `None`, length `≤ shuntCount`), from `NextScalarsB.specBL`'s `LenOk` through the header copy (`LenAt`, `tail_okL`). With `shuntCount = 1 << step ≤ 4` this is `ChLen` (≤ 4).

### D4. Finding: `from_iter`'s `Placed` on the empty point

- `FoW`'s pre asks `Placed env m x11 (x12 - x11)` even for an empty source; `HInvB`'s `SlOk` with capacity `0` says nothing of the pointer. So `hd_okB` takes `Placed env M (R .x25) (16 · len)` as an extra curried premise after `HInvB`, supplied by the entry (`ent_okBP`: the dangling `8 ≤ NEXT`) and by the tail (the `concat` result has `step + ℓ ≥ 1` elements, so its buffer is live: `tl_okB`'s last goal); `lp_loopB`'s loop predicate carries it. `HInvB` itself unchanged.

### D5. Aborts refuted

- `alloc`'s null branches (`handle_error` at 905, 923, `panic_nounwind_fmt`): from `AllocPost` (`NEXT ≥ 2^28 ≤ ptr`) under `Fits`; some pruned by the executor, the others by hand (W2 at 905, W3 at 923, W4).
- The products' capacity check (to 832): `cap_ok` for `k ≤ 3`.
- `do_reserve_and_handle` in the children's loop and `reserve`'s growth in the values loop: refuted as in `GkrT` (capacity 4, at most 3 elements).
- Every callee's abort: through its second contract's precondition at the call (`Fits` from `LX`, tag, `StreamPlaced` from `sp_at`, `sumcheck`'s count `≥ 2`, the shunt's size word owned (the step slot `sp + 0x68`), `multilinear_eval`'s buffers `Placed`).

### D6. 146 with no ghost, and the 54 glue (item 2)

- `FormEvaluateBG.PreG := ∃ ts cs, FormEvaluateB.PreB env ts cs regs m` (`@[irreducible]`, read by `preG_iff`), post `True`, by `HoldsT.exists_ghost`; `preG_lower` via `FormEvaluateB.preB_lower`; `formEvaluateGW` with budget `0`.
- `FormIdxGlue`: (a) `termDataE_of_formIn`, `idxOk_termsW`, `preB_of_formIn`, `preG_of_formIn` (needs the form's buffers below `NEXT`: `LiveFormAt`); (b) `formIdxOk_constant`, `formIdxOk_addScaled`, `formIdxOk_add`, `formIdxOk_blockForm`, `rowsIdxOk_sideStep`, `rowsIdxOk_foldl_sideStep`; (c) `formsAt_get`, `preG_of_formsAt`. Also `buildLayoutRust_idxOk`: every block coordinate of a `buildLayoutRust` layout is `FormIdxOk` against its owner's width. Finding: this is not derivable from `LayoutOk` (`LayoutOkModel.mem_busBlocksRust` drops the count blocks' coordinates), so it is proved from `buildLayoutRust` directly (`busBlocksRust_idxOk`, `tablesRust_getD_opcode` by `decide +kernel`).

## New `Pre` conjuncts: which call-site fact discharges each

- **152** (`sites2.py verifyGkrGrandProducts`: one site, `VerifyBusBalance` step 99, `a1 = x12` the depth, `a2 = x22` the transcript): `PreT` as `BusBalT` discharges it; `Ground false`: the preceding `samples(16)`'s and `sample`'s `PostB` (48's plan); `StreamPlaced`: 48's own precondition through its frame; `Fits gk depth`: 48's running bound, with `depth < 64` from the check before the call: template step 49 loads the depth from `sp + 0x150`, step 51 branches `geu x10, 64` to the error path (label 65), and steps 93 and 96 reload the same slot into `x12`, then `x11`, for the call at 99; no callee in between writes 48's frame. Then `gk_lt` bounds the budget below `2^30`. All owed by 48, not yet proved no-abort.
- **171 `specBL`**: same `PreB` as `ShuntScalarsB` (discharged in `GkrB/Children.ss_sealedB`).
- **146 `PreG`**: owed by 54 (with `FormIdxGlue.preG_of_formsAt`).

## New `Post` conjuncts: which caller uses each

- 152's `PostX`: 48 (`memory_low = &point[..log_memory]` needs the point's length; the next grind/samples need the tag). **Not given, review R1-1 (open):** the values vector's length `3`, which 48's side loop bounds-checks (`tree_values[side]`, instruction 812, `eq x23 x9 → 940`, `panicBoundsCheck`); see "Not done". `verifyGkrW`'s `NEXT' ≤ NEXT + gk depth`: 48's running bound.
- 171's `LenOkS`: 152's `ChLen`, read by the values' `multilinear_eval` budget.

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Proof.Bus.GkrB Rv64mc.Table.BoolB2c2 \
  Rv64mc.Table.BoolB2c2F Rv64mc.Proof.Layout.FormIdxGlue Rv64mc.Proof.Layout.FormEvaluateBG
-> rc=0, Build completed successfully (6192 jobs)   (scratchpad/runW8b2c2/build-final.log, before 9245107b1)
after R1 (ent_okB dropped): lake build Rv64mc.Proof.Bus.GkrB Rv64mc.Table.BoolB2c2 Rv64mc.Table.BoolB2c2F
-> rc=0, Build completed successfully (6178 jobs)   (build-r1.log; the tree committed as b04753522)
```

- Only warning in the log: the existing `Proof/Field/Reverse.lean` module-system note.
- `lean-check.sh` (warnings as errors), rc 0, each file under 16 s and 4.7 GB peak: `GkrB/Defs`, `Fin`, `Tail`, `GkrB.lean` (mine), `Entry`, `Head`, `Children`, `Products`, `ProductsLoop`, `Values`, `ValuesLoop`, `ShuntScalarsBL`, `FormEvaluateBG`, `FormIdxGlue`, `BoolB2c2`, `BoolB2c2F` (workers' reports).
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|maxHeartbeats\|—\|–"` over the 16 new files: empty. No line over 120 characters (Python `len`). No raised heartbeat limit anywhere.
- `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `GkrB.totalB`, `ShuntScalarsBL.totalBL`, `FormEvaluateBG.specG_of` and every `Table` theorem (`verifyGkrB`, `verifyGkrW`, `shuntScalarsBL`, `shuntScalarsWL`, `formEvaluateG`, `formEvaluateGW`), and on the parts' end theorems (`ent_okB`, `ent_okBP`, `hd_okB`, `ch_okB`, `prod_okB`, `va_okB`, `vl_loopB`, `val_okB`); `preG_of_formsAt` pins `[propext, Quot.sound]`.
- The `Table` theorems' hypotheses: `hnext`, keccak tables (`hd`), clmul table (`hc`), `Scaled::new`'s divisor and `from_iter`'s bound (`InData`), all in the legend.

## Not done

- **54 `table_sumcheck`**: not started as a proof. Its total proof is 15 parts (4166 lines) and its `PreB` needs the memory facts P1 to P5 of batch 1's plan; the session went to 152 (which needed the unplanned 171 contract, D3). What is ready for it: `FormEvaluateBG` (the callee the executor can take) and `FormIdxGlue` (P4 from `FormsAt` plus `FormIdxOk`, of every `buildLayoutRust` layout). Remaining plan unchanged from batch 1's defence, with P4 now stated as `∀ k, FormsAt env m (bus_forms[k]) fs_k ∧ ∀ f ∈ fs_k, FormIdxOk (width k) f` and discharged per form by `preG_of_formsAt`; its budget is a closed form in `n ≤ 30` and `T = 6`, to be proved below `2^30` as `gk_lt` is.
- The new preconditions are owed by 48 (152) and 54 (146), neither no-abort yet.
- **54's layout fact (review R1-N3).** `FormIdxGlue.buildLayoutRust_idxOk` needs `Model.buildLayoutRust len lm rows = some l`, while the chain from `build_layout` through 48 to 54 carries `LayoutOk l`. Plan: add the block-coordinate fact as a field beside `LayoutOk` (a `LayoutOkB`-style predicate), proved once from `buildLayoutRust_idxOk` at `build_layout`'s contract (`buildLayoutRust_ok`'s site, where the equation is in hand), and carry that field to 54 with `LayoutOk`, so 54 never needs the equation itself.
- **Review R1-1, open: 152's `PostB` does not give `len(values) = 3`.** On `Ok` the values vector has exactly three elements, but proving it needs the children's count `k = 3` and the values' count `= k` on the non-error path. The code reaches the products and values with fewer only if a shunt stopped early on an error and the residual's first word still reads as the `Ok` niche (`usize::MAX`): the residual checks (products at 850: `ne residual, -1 → 425`; the values' analogue) are what exclude it, and they need the error payload's first word `≠ usize::MAX`. No total or no-abort contract in the chain states that: `ShuntScalarsT.Adv` says only `start ≥ end → None`, and `NextScalarsT`/`NextScalarsB` and `multilinear_eval`'s contracts say nothing of an `Err`'s payload. The fact exists only in the functional specs (`Spec/Transcript/Repr.ResultEAt none`: `Err.f0 ≠ ResultUnit.Ok.tag`; likewise in `Spec/Transcript/ScalarsIter`). The fix is a chain, not a local change: (1) second contracts for `next_scalars` and `multilinear_eval` whose post adds, on `Err`, the payload's first word `≠ usize::MAX` (from the functional contracts by `HoldsT.of_holds_post`, or by porting); (2) `ShuntScalarsBL` and a new `ShuntEvalB` twin carrying `None ∧ start < end → residual[0] ≠ usize::MAX`; (3) `DInvB` with `k = 3 ∨ residual[0] ≠ usize::MAX`, closed by the products' check (`GInvB`: `k = 3`), and the values part carrying `len(values) = k` to `TInvB`; (4) `TInvB` to `OInvB` and `PostX` (`HInvB` needs nothing: the values reach the `Ok` only from the last tail or from the entry's `[shared, shared, count]`). Not done in this round.

## Where to look hardest

1. `Defs.LX`/`HInvB` and `lx_next`, `head_fit`: the per-layer budget accounting, and that `pL` covers every allocating call of a layer (D1's list against `GkrT`'s parts).
2. `Defs.gb_small` and its uses: that both grinds' numerators are at most `8` as the code computes them (`num_le` in `Values.lean`, the entry's constant `2`).
3. `ShuntScalarsBL.tail_okL`: `LenOk` carried from `next_scalars`' slot through the header copy.
4. D4: `hd_okB`'s extra `Placed` premise and the tail's proof of it (`tl_okB`, last bullet).
5. `FormIdxGlue.buildLayoutRust_idxOk`: the claim that `LayoutOk` cannot give it.

## Coordinator note (review R1)

Merged with R1-1 open: 152's `PostB` does not give `len(values) = 3`, which 48's side-loop bounds check (812 to 940) needs. The contract is true but incomplete for 48; the four-step fix above (error payloads never `usize::MAX` from `next_scalars`/`multilinear_eval`; the shunts 171/172 carrying it; `DInvB`/`TInvB`/`OInvB`) is B2c batch 3's first item.
