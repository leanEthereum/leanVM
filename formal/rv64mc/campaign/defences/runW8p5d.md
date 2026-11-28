# Defence: wave 8, track P5 (layout), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5d`. Base `c51aaf0f8`. Head `6ffc7381d`. Commits:

* `205dea29e` feat(formal): rv64mc Form::term, constant, col, prod return add_scaled's SelfV (item 1)
* `2950d8588` feat(formal): rv64mc Form::sum::<[Form; 3]> (204) computes Model.formSumRust, at the image
* `6ffc7381d` feat(formal): rv64mc the Form::sum over mapped triples (207) computes Model.formSumRust, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (all in `Table/LayoutP8P5d`) | hypotheses |
| --- | --- | --- | --- | --- |
| 167 | `Form::term` | `Proof/Layout/TermF.totalF` | `termSelfF`, `termSelfW` | env |
| 162 | `constant` | `Proof/Layout/ColF.constantF` (from `LayoutT.constant`) | `constantSelfF`, `constantSelfW` | env |
| 179 | `col` | `Proof/Layout/ColF.colF` | `colSelfF`, `colSelfW` | env, clmul table |
| 192 | `prod` | `Proof/Layout/ProdF.prodF` | `prodSelfF`, `prodSelfW` | env, clmul table |
| 204 | `Form::sum::<[Form; 3]>` | `Proof/Layout/SumArr3F.totalF` (over `FormAddG`) | `sumArr3F`, `sumArr3W` | env, clmul table |
| 207 | `Form::sum` over mapped triples | `Proof/Layout/SumMapF.totalF` (over `FormAddG`) | `sumMapF`, `sumMapW` | env, clmul table, the two map tables |

Item 1 is done. Item 2: 204 and 207 done; 211, 203, 209 not done. Item 3 not started (see "Not done").

## Claims common to the batch

* Only new Lean files: `git diff c51aaf0f8 --name-status` lists `A` for `Proof/Layout/{TermF,ColF,ProdF,FormAddG,SumArr3F,SumMapF}.lean` and `Table/LayoutP8P5d.lean`, `M` only for `README.md` and `notes/status.md`. No existing statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the new files (grep: empty). No line over 120 characters (Python `len`), no en- or em-dashes.
* Every `Table` theorem (12) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`; so do `TermF.totalF`, `ColF.colF`, `ProdF.prodF`, `SumArr3F.totalF`, `SumMapF.totalF`.
* Evidence (after the last edit, from `formal/rv64mc`): `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.TermF Rv64mc.Proof.Layout.ColF Rv64mc.Proof.Layout.ProdF Rv64mc.Proof.Layout.FormAddG Rv64mc.Proof.Layout.SumArr3F Rv64mc.Proof.Layout.SumMapF Rv64mc.Table.LayoutP8P5d` -> `Build completed successfully (5474 jobs).`; no warning from these modules (only the pre-existing `Reverse.lean` note). Per file (`lean-check.sh`): `TermF` 10.8 s, `ColF` 4.3 s, `ProdF` 8.9 s, `FormAddG` 2.3 s, `SumArr3F` 8.8 s, `SumMapF` 8.8 s, `Table/LayoutP8P5d` 2.3 s; peaks at most 4.1 GB.

## D1. Item 1: the builders return `SelfV` (`TermF`, `ColF`, `ProdF`)

* **What.** Second total contracts whose postcondition is `AddScaledVals.SelfV` (the `FormIn` of the old post plus `Sep` for each term), preconditions unchanged:
  * `TermF.specF env p i := ∀ ms c lo q cap, (∀ x ∈ ms, x < 2 ^ 64) → HoldsT … (Term.Pre … ∧ TermWin …) (fun regs _ _ m' => SelfV env lo (regs .x10) m' [(ms, c)]) Term.Out AbortStop`.
  * `ColF.constantSpecF`, `ColF.colSpecF`, `ProdF.prodSpecF`: as `ConstantT.specT`, `ColT.colSpecT`, `ProdT.prodSpecT` with post `SelfV env (env.next m) (regs .x10) m' (Model.…Rust …).terms`.
* **Why the index hypothesis on `term`.** `Sep` asks each index below `2^64`; `term` stores `ofNat` words, so a `Model` monomial with a larger index is not determined by memory. It is a fact of the ghost value, not of the state, so it is a hypothesis of the contract (outside `HoldsT`), which keeps the executor's goals identical to `TermT`'s. Discharged in `col`/`prod` by `(regs .x11).isLt` (`ColF`) and `ProdF.idx2`.
* **Why `Sep` holds** (`TermF.chain_selfV`): the term's monomial lies in `[lo, NEXT at entry)` (`Term.Pre`'s `BufIn`), the term block is `alloc`'s, at or above `NEXT at entry`, so the monomial ends at or below the block (`hqr`, the same fact `chain_post` uses); `sret` is outside `[lo, NEXT at entry)` (`Term.Pre`'s `Apart`), so the monomial is apart from the header (`hqa`). The monomial's pointer word in the block is the pre's `q` (`hQ`).
* **`constant` needs no run**: its one monomial is empty, so `Sep` holds by the `len = 0` disjunct (`ColF.selfV_of_nil`); `constantF` is `ConstantT.specT` with its post weakened (`Isa.TContract.mono`).
* **`col`, `prod`**: `ColT.total`, `ProdT.total` copied with `term`'s contract replaced by `TermF.specS` (`specF` with its post sealed by `AddScaledF.Hide`, so the executor keeps it as one hypothesis), the extra index argument given at the call; the final `exact hret1_16` is unchanged. `TermF.totalS` seals its own post likewise.
* **Pre at the sites** (`sites2.py term`: `Col` 25, `Constant` 10, `Prod` 33; `sites2.py constant/col/prod`: the `Flushes` builders, `flushes_*`, `layout_limb`, `build_layout`, `verify_bus_balance`): the preconditions are exactly the total contracts', so every site discharges them as it does today. The only new obligation is `term`'s index bound, met inside `col`/`prod`.
* **Post users**: `add`/`add_scaled`'s callers (`FormAddF.PreF`, `AddScaledF.PreF`), when a builder's result is `self` (for example `verify_bus_balance` 725, `block_form = constant(side_beta)`); a builder's result as `other` needs only `FormIn` and the index bound (`OthV`), which these posts also give.

## D2. `FormAddG`: `add`'s contract with its ghosts chosen by the state

* **What.** `SpecG env p i need := ∀ lo, HoldsT (PreG env lo) (PostG env lo) FormAddT.OutT AbortStop`, `PreG := APre ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m)`, `PostG := APost ∧ Hide (∀ f os lo2 hi2, Extra … regs m → SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms)`; `Extra` is `FormAddF.PreF`'s value conjuncts. `specG_of : FormAddF.SpecF → SpecG`.
* **Why.** `rv_autoT … using [h]` drops a contract whose instance still has metavariables (`specForT`, `pf.hasExprMVar`), so a caller with several `add` calls (204: three; 207: one per pass of a loop) would need its run cut at each call to name the ghosts. With `SpecG` the caller names `add` once (`hadd (env.next m)`; `lo` is the same at every call, `NEXT` at the caller's entry).
* **Soundness.** `HoldsT.exists_ghost` (a family of contracts gives one whose pre is "some ghost satisfies its pre" and whose post is that ghost's) is a direct unfolding of `TContract`. The `∀` in `PostG` is sound because the values are determined by memory: `termIn_unique` (same pointer, length below `2^63`, words `ofNat` of indices below `2^64`, coefficient by `limbs_inj` from `Model.ofLimbsW_limbs`), `elems_unique`, `formIn_unique`, hence `selfV_unique` (indices from `Sep`) and `othV_unique` (indices from `OthV`, length from `a3`). `lo` is a parameter, not chosen, since `SelfV lo` of the result depends on it.

## D3. 204 `Form::sum::<[Form; 3]>` (`SumArr3F`)

* **Contract.** `PreF f0 f1 f2 lo2 hi2 := SumArr3T.PreT ∧ ArrV`, `ArrV`: the three elements `FormIn lo2 hi2 m (a1 + 24 j) fj`, `hi2 ≤ NEXT`, indices below `2^64`. `PostF := SumArr3T.PostT ∧ SelfV env (env.next m) (regs .x10) m' (Model.formSumRust [f0, f1, f2]).terms`.
* **Proof.** `SumArr3T.total`'s run over `SpecG` (`totalS`, pre and post sealed as `PreFS`, `PostFS`), reusing `zero_ok`, `pre_at`, `after`, `step`, `fin_ok`. Each `add` call gives two goals (`APre`, discharged as before by `pre_at`; the `Hide` one by `ex_at`); after each call `hretk_17` (the sealed post) applied to the same `ex_at` gives the sum's `SelfV` at `top - 96`, moved to `top - 72` by `step_v` and to `sret` by `fin_v` (both `FormAddF.selfV_move`). `zero_v`: `Form::zero()` (`(0, 8, 0)`) is a `SelfV` of `[]`.
* **`ex_at`** (`OthV` of each element): the element's `FormIn` kept from the entry (header in the caller's frame, region below `NEXT at entry`, by `k0`); the sum's header `top - 72` is above `heapEnd ≥ hi2`; the sum's buffer is `Fresh40` since the entry, so empty or at or above `NEXT at entry ≥ hi2`; the length is `vecLen` of the element.
* **Site** (`sites2.py sumArrFormN3`: `flushes_deref` 89, `a0 = sp + 0x18`, `a1 = sp + 0x30`): the three forms `col(lane, 0)`, `prod(fPc, lane, 0)`, `prod(fFp, lane, 0)` are built just before into the array; with `lo2` the `NEXT` before the first builder and `hi2` the `NEXT` after the last, each builder's `FormIn [NEXT before it, NEXT after it)` widens to `[lo2, hi2)`, and the indices are registers' `toNat`. Owed by `flushes_deref`'s future functional proof (row 204).
* **Post user**: `flushes_deref` (its `formSumRust (gated …)`).

## D4. 207 the sum over mapped triples (`SumMapF`)

* **Contract.** `PreF lane := SumMapT.PreT ∧ SliceV env lane regs`; `SliceV`: `24 |lane| = a2 - a1`, every number of `lane` below `2^64`, and for every memory with `env.Static`, the slice's three words of triple `n` are `ofNat` of its numbers. `PostF lane := SumArr3T.PostT ∧ SelfV env (env.next m) (regs .x10) m' (Model.formSumRust (mapF lane)).terms`, `mapF lane := lane.map fun t => prodRust (T0.getD t.1 0) (T1.getD t.2.1 0) t.2.2` with `T0`, `T1` the template's two tables' words as numbers.
* **Why `SliceV` is "wherever the static data hold".** The slice is a static table (both callers pass a `d_c48`/`d_c72` table); stating it over `Static` makes it memory-independent, so no frame argument is needed across the loop's calls (every state in the loop has `env.Static`, `Inv`'s third conjunct).
* **Proof.** `SumMapT.loop` again (`loopF`) with `LInvF` = `LInv` plus the running sum at `top - 144` a `SelfV` of `formSumRust ((mapF lane).take j)`; `finF` = `SumMapT.fin` with the value moved to `sret` (`fst_v`); `totalF` as `SumMapT.total` (`entry_v` for the empty sum). In a pass, `prod` is `ProdAlT.prodSpecT` (ghost-free), `add` is `SpecG`. `form_eq`: the `prod` the pass builds is `(mapF lane)[j]` (cursor `P = a1 + 24 j + 16`; the triple's words from `SliceV`; the bounds checks `≤ 1`, `< 2` give the table indices below `2`; `tab_word` reads the tables by `DataRef.InData.words`). `ex_at`: `prod`'s fresh result `FormIn [NEXT before prod, NEXT after)` is `other`; the sum's buffer is below `NEXT before prod` (`Fresh40`), its header at `top - 120` (copied by `cpS`) above the heap. `sum_take_succ`: one more fold step.
* **Sites** (`sites2.py sumMapIterTUsizeUsizeU64H42051e64`: `flushes_arith` 116 and 137, `a1` the tables `d_c48_d54022a9` (6 words: `[(0,0,0),(1,1,0)]`) and `d_c72_414ecd3a` (9 words: `[(0,1,0),(1,0,0),(1,1,1)]`), `a2 = a1 + 48`, `a1 + 72`): `SliceV` of `towerLanesRust`'s two lanes follows from each table's `DataRef.InData` (the words match `TOWER_LANES` in order); `PreT` as today. Owed by `flushes_arith`'s future functional proof (row 207).
* **Post user**: `flushes_arith` (`towerLanesRust.map fun lane => formSumRust (lane.map …)`); that `mapF`'s tables `[5, 6]`, `[7, 8]` are `va`, `vb` of the Model is the caller's to check.

## Not done

* **211 `Form::sum` over the flattened option, 203 over the chained `IntoIter`s.** Not started. Both keep the running sum in registers between the `add`s (`FormRegT.FormR`), so the invariant needs a register form of `SelfV` (the header words `(c, q, l)` a `SelfV` wherever they are stored at or above `NEXT`), and both copy their elements into the frame by `memcpy` (`FormIn` moved by the copied words, `cp_word`), with `Option<Form>` elements (capacity `-1` for `None`) and an alive range; the precondition must give the present forms' values (`filterMap` of the alive range). Estimated a few hours each; the shared piece (`SelfR`, `FormIn` across `memcpy`) is the obstacle.
* **209 `layout_limb`.** Depends on 211's functional contract (its product path sums an `Option<[Option<Form>; 3]>`); its other paths are `col`/`constant` into `sret`, which `colSelfF`/`constantSelfF` now give.
* **Item 3 (`state_derived` 194, `state_step` 205, `counted` 198, `memory` 197).** Not started (budget). `state_derived` is a re-run of `StateDerivedT` (992 lines) over `PairW.SpecF`, with `constantSelfF`/`colSelfF` for the new forms and row 194's owed condition (`npc`, `nfp` allocated after `self`'s buffers) for `PairW.HeldIn`.

## Where to look hardest

1. `FormAddG.specG_of`'s `∀` post: that `selfV_unique`/`othV_unique` really make every `Extra` witness the run's (in particular `othV_unique` needs equal lengths, from `a3`, and the `Form` structure eta in `ef`).
2. `TermF.chain_selfV`'s apartness from the header in the `top ≤ a` case (`sret` above the stack's slots: the monomial ends below `heapEnd ≤ stackLimit ≤ top`).
3. `SumMapF.SliceV` as the right precondition (static table) and `form_eq`'s address arithmetic (`P - 16`, `P - 8`, `P` the triple).
4. `SumArr3F.ArrV`'s common region `[lo2, hi2)` at `flushes_deref` 89 (argued, not discharged in Lean; the callers are class D).
5. That `col`/`prod`'s new `exact hret1_16` closes a sealed `Hide (SelfV …)` goal: the post's `Model.colRust`/`prodRust` terms list matches `term`'s ghost list after the same `simpa`/`rw [hmin, hmax]` as in `ColT`/`ProdT`.
