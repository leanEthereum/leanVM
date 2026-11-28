# Defence: wave 8, track P5 (layout), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5e`. Base `1e562c579`. Head `2322590e9`. Commits:

* `eff769125` feat(formal): rv64mc a self value held in registers (SelfR) and an Option<Form> moved by a copy (OptV) (item 1)
* `63e9dda4c` feat(formal): rv64mc Form::sum over the flattened option (211) computes Model.formSumRust, at the image
* `b5575e0c6` feat(formal): rv64mc Form::sum over the chained IntoIters (203) computes Model.formSumRust, at the image
* `2322590e9` feat(formal): rv64mc layout_limb (209) computes Model.layoutLimbRust, at the image

Paths below are relative to `formal/rv64mc/`.

## Summary

| idx | function | proof | `Table` (all in `Table/LayoutP8P5e`) | hypotheses |
| --- | --- | --- | --- | --- |
| (shared) | `SelfR`, `OptV` | `Proof/Layout/FormRegF` | - | - |
| 211 | `Form::sum` over the flattened `Option<[Option<Form>; 3]>` | `Proof/Layout/SumFlatF.totalF` | `sumFlatF`, `sumFlatW` | env, clmul table |
| 203 | `Form::sum` over `IntoIter<Form, 3>.chain(IntoIter<Form, 2>)` | `Proof/Layout/SumChainF.totalF` | `sumChainF`, `sumChainW` | env, clmul table |
| 209 | `layout_limb` | `Proof/Layout/LayoutLimbF.totalF` | `layoutLimbF`, `layoutLimbW` | env, clmul table |

Items 1 and 2 are done. Item 3 (`state_derived` 194, `state_step` 205, `counted` 198, `memory` 197) is not started (see "Not done").

## Claims common to the batch

* Only new Lean files: `git diff 1e562c579 --name-status` lists `A` for `Proof/Layout/{FormRegF,SumFlatF,SumChainF,LayoutLimbF}.lean` and `Table/LayoutP8P5e.lean`, `M` only for `README.md` (two bullets extended, one `Table/` name added) and `notes/status.md` (rows 203, 209, 211). No existing statement, spec or proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the new files (`grep ... | wc -l` -> `0`). No line over 120 characters (Python `len`), no en- or em-dashes.
* Every `Table` theorem (6) pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`; so do `SumFlatF.totalF`, `SumChainF.totalF`, `LayoutLimbF.totalF`.
* Evidence (after the last edit, from `formal/rv64mc`): `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FormRegF Rv64mc.Proof.Layout.SumFlatF Rv64mc.Proof.Layout.SumChainF Rv64mc.Proof.Layout.LayoutLimbF Rv64mc.Table.LayoutP8P5e` -> `Build completed successfully (5544 jobs).`, no warning from these modules (only the pre-existing `Reverse.lean` note). Per file (`lean-check.sh`): `FormRegF` 2.3 s, `SumFlatF` 11.6 s, `SumChainF` 19.5 s, `LayoutLimbF` 11.9 s, `Table/LayoutP8P5e` 2.4 s; peaks at most 4.6 GB.

## D1. Item 1: `SelfR` and `OptV` (`FormRegF`)

* **What.** `SelfR env lo M c q l acc := ∀ M' a, M'[a] = c → M'[a+8] = q → M'[a+16] = l → (∀ b < NEXT M, M'[b] = M[b]) → NEXT M ≤ NEXT M' → NEXT M ≤ a → SelfV env lo a M' acc`. `OptV lo2 hi2 M e : Option Form → Prop`: `none` is `M[e] = -1`, `some f` is `FormIn lo2 hi2 M e f`.
* **Why a transport form.** The running sum lives in registers between the `add`s; what a caller of `add` needs is a `SelfV` at the slot where the words are stored (`top - 104` in 211, `top - 152` in 203) and, at the end, at `sret`. Stating `SelfR` as "the words, stored at or above `NEXT` of an agreeing memory, are a `SelfV`" makes all three uses one application, and its keep lemma is composition (`SelfR.keep`). `SelfV`'s `Sep` names the header address only through "monomials apart from the header", which holds at any `a ≥ NEXT M` since every monomial lies below `NEXT M`; that is exactly `FormAddF.selfV_move`'s hypothesis, so `SelfR.of_selfV` is `selfV_move` (no hypothesis on the source address).
* **Claims.** `SelfR.of_selfV`, `SelfR.keep`, `selfR_zero` (`Form::zero()`'s `(0, 8, 0)` holds `[]`), `OptV.move` (a copy of the three words and the region kept: `memcpy` or word stores), `OptV.some_ne` (a present `Form`'s capacity word is below `2^63`, so not `-1`), `OptV.eq_some`.
* **Not vacuous.** `SelfR` is used only in loop invariants, where it is established (`selfR_zero`, `of_selfV` after each `add`) and consumed (`ex_at`, `fin_v`); its universally quantified form is never assumed from outside.

## D2. 211 the sum over the flattened option (`SumFlatF`)

* **Contract.** `PreF os lo2 hi2 := SumFlatT.PreT ∧ ValF`, `ValF`: if the tag `a1[0] = 1` then each of the three elements at `a1 + 24 i + 24` is `OptV lo2 hi2 m _ (os.getD i none)`, `hi2 ≤ NEXT`, every index of every present `Form` below `2^64`. `PostF os := SumArr3T.PostT ∧ SelfV (NEXT at entry) sret m' (formSumRust (flatV os m a1)).terms`, `flatV`: if the tag is `1`, `present os s e = ((os.take e).drop s).filterMap id` (`s`, `e` the alive range words), else `[]`.
* **Model.** `layout_limb`'s `Form::sum([a.map(..), a.map(..), b.map(..)].into_iter().flatten())` is `formSumRust ([..].filterMap id)` (`Model.layoutLimbRust`); with tag `1`, range `0..3` and `os` of length 3, `present os 0 3 = os.filterMap id` (`LayoutLimbF.flatV_ob`, by `rfl`).
* **Proof.** `SumFlatT`'s run again over `FormAddG.SpecG` (instantiated at `NEXT at entry`, so `using` has no metavariable). `LInvF` is `SumFlatT.LInv` restated with `E` the entry's end word, `s ≤ J`, the copied elements `ElemsV` (`OptV` at `el top i`) and `SelfR` of `formSumRust (present os s J)`. A skip (capacity `-1`) keeps the value (`skip_v`: the element is `none` by `OptV.some_ne`); an `add` adds the present element (`add_v`, `sum_snoc`, with `addRust A ⟨f.terms⟩`). `ex_at`: `self` the sum stored at `top - 104` (from `SelfR`), `other` the copied element (`FormIn` kept by the stores, region `[lo2, hi2)` below `NEXT at entry ≤` the header and the sum's fresh buffer). `elemsV_add`: the copied elements' headers (in `[top - 200, top - 128)`) and their region (below `hi2 ≤ NEXT at entry`) are outside `add`'s writes. `after_cpV`: the elements copied by `memcpy` (word by word through `cp_word`, as `SumFlatT.after_cp`). `fin_v`: the words stored at `sret`.
* **Site** (`sites2.py sumFlattenIntoIterOptionFormN3`: `Verifier/Layout/LayoutLimb 95`, `a1 = sp`): discharged in Lean by 209's proof (`LayoutLimbF.valF_ob`), see D4.
* **Post user**: `layout_limb` (D4).

## D3. 203 the sum over the chained iterators (`SumChainF`)

* **Contract.** `PreF fs1 fs2 lo2 hi2 := SumChainPartsT.PreT ∧ ValC`, `ValC`: tag at `a1` is `1` -> `FormsV lo2 hi2 m (a1 + 8) fs1 3` (length 3, element `i` at `a1 + 8 + 24 i + 16` a `FormIn` of `fs1.getD i {}`); tag at `a1 + 96` is `1` -> `FormsV ... (a1 + 104) fs2 2`; `hi2 ≤ NEXT`; indices below `2^64`. `PostF := PostT ∧ SelfV (NEXT at entry) sret m' (formSumRust (chainV fs1 fs2 m a1)).terms`, `chainV = part1 ++ part2`, each part the alive range `slice fs s e = (fs.take e).drop s` when its tag is `1`, else `[]`.
* **Why lengths in `FormsV`.** `IterF` asks every element to be a `Form`, so the slice of a list shorter than `n` would not match the binary; with `fs.length = n`, `slice_succ` is `take_add_one` and `getD = getElem`.
* **Proof.** `SumChainT`'s structure again: `loop1F` (invariant `LInv1F`: `LInv1` with `T` the entry's second tag (an equality, so the exit can split on it), `E` the entry's end, `SelfR` of `formSumRust (slice fs1 s1 J)`), `seg2F` (the second iterator's word-by-word copy, `after_cp2V`; the sum kept by `SelfR.keep`), `loop2F` (`LInv2F`: `SelfR` of `formSumRust (part1 ++ slice fs2 s2 J)`), and `finF`. `store_v`, `drop_v` keep `SelfR` across the frame store and `partial_drop`. `sum_succ` folds one element.
* **Pitfall met.** In `seg2F`, a hypothesis `∀ x, ... → M.getMem x = m.getMem x` (`base_keep`) in the context made the executor rewrite the second iterator's loads, so the copy's memory no longer matched `cp2`; the fix is to derive the two facts needed (`k104`, `k112`), `clear kB`, and seal the derived equalities as `True → _`. Recorded here rather than in the notes (it is the known "seal what the executor would use" rule).
* **Site** (`sites2.py sumChainIntoIterFormN3IntoIterFormN2`: `Verifier/Layout/FlushesDeref 68`, `a1 = sp + 0x30`): `ValC` owed by `flushes_deref`'s future functional proof: its five forms (`gated(V3[0])`'s three, then `prod(F_PC, PC, 2)`, `prod(F_FP, FP, 0)`) are builders' `SelfV`s, so `lo2` the `NEXT` before the first builder and `hi2` the `NEXT` at the call, with `LayoutLimbF.formIn_lo` (new, the lower-end widening the R1 review of batch 4 asked for) and `formIn_mono`. Argued, not discharged in Lean (the caller is class D).
* **Post user**: `flushes_deref` (`formSumRust (gated (v3.getD 0 0) ++ [..])`).

## D4. 209 `layout_limb` (`LayoutLimbF`)

* **Contract.** `PreF := LayoutLimbT.PreT ∧` the three option tags (`a1`, `a3`, `a6`) each `0` or `1`. `PostF := PostT ∧ SelfV (NEXT at entry) sret m' (limbV regs).terms`, `limbV regs := layoutLimbRust (optW a1 a2) (optW a3 a4) a5.toNat (optW a6 a7)`, `optW t v := if t = 1 then some v.toNat else none`.
* **Why the tag precondition.** The binary tests `even`'s tag by `and 1` but combines tags by `or` (`a`'s tag is `missing.tag | even.tag`, `b`'s `missing.tag | odd.tag`) and tests `b`'s by `and 1` on that `or`; these agree with the Rust semantics only when tags are `0`/`1`. A tag `2` (impossible for a Rust `Option`) would make the binary and any one-bit model disagree. Owed by `flushes_keccak` (the lanes' `Option<usize>` it loads at both sites, `sites2.py layoutLimb`: `FlushesKeccak 269`, `281`).
* **Callee contracts.** `col` and `prod` are taken with both their aligned contract (for `FormT` via `FormAl`, as in `LayoutLimbT`) and their `self` contract (`ColF.colSpecF`, `ProdF.prodSpecF`), combined by `and_post` (`HoldsT.of_holds` with the second contract's `holds_abort`, the `Windows` conjunct supplied from the `HoldsT` precondition). `constant`'s `SelfV` needs no second contract (empty monomial, `ColF.selfV_of_nil`).
* **Paths.** `p23F` (col into `sret`: its `SelfV` at `NEXT` after the dead `constant`, lowered by `selfV_lo`); `p97F` (`constant(0)` at `top - 272`, its `SelfV` moved to `sret` by `selfV_move`, value `constantRust 0` by `ofLimbsW_zero`); `p39F`, `p57F`, `finF` (sum path). `OptVal env m M c s o`: `none` is `c = -1`, `some f` the slot holding capacity `c` and `FormIn (NEXT at entry) (NEXT M)` with indices below `2^64` (from the builder's `SelfV`, `FormAddG.selfV_idx`). `slot_v` creates one for the builder's slot and keeps the others (header outside the builder's `sret`, region below `NEXT`). `valF_ob` turns the three into `SumFlatF.ValF` at the option built by `ob` (its tag `1`, range `0..3`, elements the slots' words by `ob_rd`), with `lo2 = NEXT at entry`, `hi2 = NEXT` at the call; the sum's ghosts are applied (`hsum [o0, o1, o2] (NEXT m) (NEXT M)`) so `using` sees no metavariable. `flatV_ob` reads the option's tag and range back.
* **Each path's value** is a hypothesis of the path lemma in its head's registers (`hv`), discharged at the entry from the executor's branch conditions (16 goals) by four Model lemmas: `limbV_col` (`a` present, `b` present and equal: `ult_xor`), `limbV_const` (both absent), `limbV_57` (`a` absent, `b` present: label 35, two `None` products), `limbV_39` (`a` present, `b` absent or different). Each is a case split on the three tags (`simp_all [optW, layoutLimbRust]`); the contradictory tag combinations close by `simp`.
* **Post users**: `flushes_keccak`'s `keccakCellRust` values (`layoutLimbRust` of the lanes), cloned into `Flushes::memory`'s vector (needs `FormIn` and the index bound, both in `SelfV`).

## Not done

* **Item 3 (`state_derived` 194, `state_step` 205, `counted` 198, `memory` 197).** Not started (budget). `state_derived` is a re-run of `StateDerivedT` (992 lines) over `PairW.SpecF` with `colSelfF`/`constantSelfF` for its new forms and row 194's owed condition; `state_step` (23 instructions) then follows from it; `counted` and `memory` need `Flushes::pair`'s functional contract (row 200, done) and `CloneFormsF`-style values for the concatenated sides.
* `HoldsT.exists_ghost` (review R1-3 of batch 4) is still in `FormAddG`; `and_post` (D4) is likewise general and lives in `LayoutLimbF`. Both can move to a `Core/` file at the merge.

## Where to look hardest

1. `FormRegF.SelfR`'s quantifier shape (D1): that `of_selfV` really needs no condition on the source address (the target's `NEXT M ≤ a` is what `selfV_move` asks), and that every consumer supplies `NEXT M ≤ a` from the frame (`top - 104`, `top - 152`, `sret`).
2. `SumFlatF.ValF` and `flatV` (D2): the tag test is `= 1` in the binary (`hc_1 : … = 1#64` at the branch), and elements outside the alive range are still required to be `OptV` (as `SumFlatT.PreT` already requires `OptF` of all three).
3. `SumChainF.LInv1F`'s `T = m.getMem (a1 + 96)` and the fin/seg split in `loop1F` (`hc : ¬ T = 1` gives `part2 = []`).
4. `LayoutLimbF.PreF`'s tag condition (D4) as the right precondition, and the four `limbV_*` lemmas against `Model.layoutLimbRust` (`a = even.or missing`, `b = odd.or missing`, the `a = b` test).
5. `LayoutLimbF.valF_ob`'s address arithmetic (`top - 272 + 24 j + 24` against `ob`'s element slots, reused from `ob_opt`).
