module

import Zkvm.Cost.Price.Extractor.LinkDescent
import Zkvm.Cost.Price.Extractor.LinkLevels
public import Zkvm.Cost.Extractor.CompiledEntry
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Price.Extractor.Descent
import Zkvm.Cost.Price.Extractor.LinkTransforms
import Pcs.Whir.Fast.SubsetsCheck
public import Zkvm.Cost.Extractor.CompiledDescent
import Zkvm.Cost.Price.Extractor.LinkLocatorWht
public import Zkvm.Cost.Price.Extractor.Erasure
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# Compiled prices within the models: the erasure decoder

`f.price ≤ fooM` (`Price/Extractor/Erasure.lean`) for the compiled erasure decoder
(`erasureDecWithC`, `Cost/Extractor/CompiledDescent.lean`) and its callees, on `2^N` columns and
`2^(m+1)` lanes, `N, m < 61`: the library's list functions (`length`, `take`, `drop`, `++`,
`filter`, `any`, `finRange`, `log2`), a limb's interpolation (`scaledVals`, `limbInterp`,
`laneLimb`), the locator's values (`locVals`), the word's (`erasureInterp`), the check
(`badCols`, `checkStage`), the subsets (`subsetAt`, `firstNear`, `subsetDec`).

`scaledVals` inverts only where the locator's values vanish: at most `|T|` points
(`card_locVals_zero`, the locator being `∏_{t ∈ T} (X − x_t)`, `getD_locVals`).

**`erasureDecWith_le`**: `erasureDecWithC.price hatTable dc (2^N) d m QA cols ≤
erasureDecWithM N d m |cols|` where at most four subsets are tried.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto Cost.Ram.Auto.Pcs.Whir.Fast _root_.Pcs.Whir.Fast
  LeanVM.Parameters Common.Parameters
open Cost.Ram.Lang.Rewrite
open Cost.Ram.Lang.Rewrite (ofFnFrom)
open _root_.Pcs.Whir.Sound (AV)

public section

/-! ## Lists -/

/-! ## The locator's zeros -/

/-- A sum of a test's prices: the count of the points passing it. -/
theorem sumTo_ite_card (q : ℕ → Prop) [DecidablePred q] (c : ℕ) : ∀ n,
    sumTo (fun i ↦ if q i then c else 0) n = ((Finset.range n).filter q).card * c
  | 0 => by simp [sumTo]
  | n + 1 => by
    rw [sumTo, sumTo_ite_card q c n, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp), Nat.succ_mul]
    · rw [Nat.add_zero]

/-- **The locator's values vanish at most `|T|` times** on `U_N`: they are those of
`∏_{t ∈ T} (X − x_t)` (`getD_locVals`), at distinct points. -/
theorem card_locVals_zero {N : ℕ} (hN : N < 64) (T : List ℕ) (hTN : ∀ t ∈ T, t < 2 ^ N) :
    ((Finset.range (2 ^ N)).filter fun p ↦ (locVals N T).1.getD p 0 = 0).card ≤ T.length := by
  classical
  have h64 : ∀ p < 2 ^ N, p < 2 ^ 64 := fun p hp ↦
    hp.trans_le (Nat.pow_le_pow_right (by norm_num) hN.le)
  calc _ ≤ T.toFinset.card := Finset.card_le_card fun p hp ↦ by
        obtain ⟨hp, h0⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_range] at hp
        rw [(getD_locVals hN hTN hp).1, Lagrange.eval_nodal] at h0
        obtain ⟨t, ht, hpt⟩ := Finset.prod_eq_zero_iff.mp h0
        rw [sub_eq_zero] at hpt
        have htp : p = t := K.ofBits_injOn (h64 p hp) (h64 t (hTN t (List.mem_toFinset.mp ht)))
          hpt
        exact htp ▸ ht
    _ ≤ T.length := List.toFinset_card_le T

/-! ## A limb -/

/-- `scaledVals` on values `Lv` with at most `z` zeros on the `2^N` points. -/
theorem scaledVals_le {N z : ℕ} (hN : N < 61) (Lv dLv w : Array K)
    (hz : ((Finset.range (2 ^ N)).filter fun p ↦ Lv.getD p 0 = 0).card ≤ z) :
    scaledVals.c0.price N Lv dLv w ≤ scaledValsM N z := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have e := sumTo_ite_card (fun p ↦ Lv.getD p 0 = 0) (2 * arrGet + call 1 + kInv + kmul) (2 ^ N)
  have hc := Nat.mul_le_mul_right (2 * arrGet + call 1 + kInv + kmul) hz
  have hsum : sumTo (fun p ↦ arrGet + word + case +
      (if Lv.getD p 0 = 0 then 2 * arrGet + call 1 + kInv + kmul else 0) + step) (2 ^ N) =
      2 ^ N * (arrGet + word + case + step) +
        sumTo (fun p ↦ if Lv.getD p 0 = 0 then 2 * arrGet + call 1 + kInv + kmul else 0)
          (2 ^ N) := by
    rw [← sumTo_const (arrGet + word + case + step), ← sumTo_add]
    exact congrArg (sumTo · _) (funext fun i ↦ by omega)
  rw [scaledVals.c0.price_eq, scaledValsM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le (n := 2 ^ N) (by omega) _ _ (fun p ↦ arrGet + word + case +
      if Lv.getD p 0 = 0 then 2 * arrGet + call 1 + kInv + kmul else 0) fun p ↦ by
    rw [scaledVals.c0.lam0.price_eq]
    bound_by [invItohTsujii_le]
    split <;> link_norm <;> link_omega]
  rw [hsum, e]
  bound_ops
  link_norm
  link_omega

theorem limbInterp_le (ht : Array (Array K)) (dc : Array K) {N z : ℕ} (hN : N < 61)
    (Lv dLv w : Array K)
    (hz : ((Finset.range (2 ^ N)).filter fun p ↦ Lv.getD p 0 = 0).card ≤ z) :
    limbInterp.c0.price ht dc N Lv dLv w ≤ limbInterpM N z := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [limbInterp.c0.price_eq, limbInterpM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + letIn + word + case + kmul)
    (by omega) _ _ (fun p ↦ by
      rw [limbInterp.c0.lam0.price_eq]
      split <;> link_norm <;> link_omega), scaledVals_le hN Lv dLv w hz]
  bound_by [interp_le (m := N) (by omega), novelDeriv_le dc (m := N) (by omega),
    evalOn_le ht (m := N) (R := 0) (by omega)]
  bound_ops
  link_norm
  link_omega

theorem getD_pair_le (a b : K) (l : Fin 2) : List.getD.c0.price [a, b] l 0 ≤ 800 := by
  have := Sharp.getInternal_le [a, b] l (by omega)
  rw [List.getD.c0.price_eq]
  generalize ([a, b][(l : ℕ)]? : Option K) = o
  cases o <;> (dsimp only; link_norm; link_omega)

theorem laneLimb_le {N : ℕ} (hN : N < 61) (QA : AV) (k : ℕ) (l : Fin 2) :
    laneLimb.c0.price N QA k l ≤ laneLimbM N := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [laneLimb.c0.price_eq, laneLimbM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + 2 * Cost.Ram.Price.field + 2 * ctor 2 + loop 2 0)
    (by omega) _ _ (fun p ↦ by
      rw [laneLimb.c0.lam0.price_eq]
      bound_by [getD_pair_le]
      link_norm
      link_omega)]
  bound_ops
  link_norm
  link_omega

/-! ## The word -/

theorem locVals_le {N : ℕ} (hN : N < 61) (T : List ℕ) (hT : ∀ t ∈ T, t < 2 ^ 64) :
    locVals.c0.price N T ≤ locValsM N T.length := by
  have : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [locVals.c0.price_eq, locValsM, length_ofFnFrom]
  grw [locWht_le hN T hT, Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := locE) (by omega) _ _
    (fun p ↦ by
      rw [locVals.c0.lam0.price_eq]
      unfold locE
      split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

theorem erasureInterp_le (dc : Array K) {N m : ℕ} (hN : N < 61) (hm : m < 61) (QA : AV)
    (T : List (Fin (2 ^ N))) :
    erasureInterp.c0.price Pcs.Prover.hatTable dc (2 ^ N) N m QA T ≤
      erasureInterpM N m T.length := by
  have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ (m + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hz := card_locVals_zero (N := N) (by omega) (T.map (·.val)) (fun t ht ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht; exact x.isLt)
  rw [List.length_map] at hz
  rw [erasureInterp.c0.price_eq, erasureInterpM, length_ofFnFrom, length_ofFnFrom]
  grw [Sharp.map_le (c := 0) _ _ _ (fun x _ ↦ by
      rw [erasureInterp.c0.lam0.price_eq]; link_norm; link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (m + 1)) (c := interpLaneM N T.length)
        (by omega) _ _ (fun k ↦ by
      rw [erasureInterp.c0.lam1.price_eq, length_ofFnFrom]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + ctor 2)
          (by omega) _ _ (fun p ↦ by
        rw [Auto.Pcs.Whir.Sound.novelInvE.c0.lam2.price_eq]; link_norm; link_omega)]
      bound_by [laneLimb_le hN, limbInterp_le (z := T.length) Pcs.Prover.hatTable dc hN _ _ _ hz]
      rw [Fin.ofNat.c1.price_eq, Fin.ofNat.c1.price_eq]
      bound_ops
      unfold interpLaneM
      link_norm
      link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := ofFn (2 ^ (m + 1)) (2 * arrGet)) (by omega) _ _
      (fun x ↦ by
        rw [erasureInterp.c0.lam2.price_eq, length_ofFnFrom]
        grw [Sharp.ofFnFrom_le_const (n := 2 ^ (m + 1)) (c := 2 * arrGet) (by omega) _ _ (fun k ↦ by
          rw [erasureInterp.c0.lam2.lam0.price_eq]; link_norm; link_omega)]
        bound_ops
        link_norm
        link_omega)]
  have := locVals_le hN (T.map (·.val)) (fun t ht ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht; omega)
  rw [List.length_map] at this
  bound_ops
  link_norm
  link_omega

/-! ## The check and the subsets -/

theorem badCols_le {n m : ℕ} (hm : m < 61) (QA V : AV) (cols : List (Fin n)) :
    Pcs.Whir.Sound.badCols.c0.price m QA cols V ≤ badColsM m cols.length := by
  have : 2 ^ (m + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Pcs.Whir.Sound.badCols.c0.price_eq, badColsM]
  grw [filter_le (c := 2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word + 2 * call 2 +
      closure 3 + loop (2 ^ (m + 1)) 0 + loop (2 ^ (m + 1)) (2 * arrGet + eEq + 2 * case)) _ _ _
      (fun x _ ↦ by
    rw [Pcs.Whir.Sound.badCols.c0.lam0.price_eq]
    grw [finRangeFrom_le (n := 2 ^ (m + 1)) (by omega) _ 0 (Nat.sub_zero _),
      any_le (c := 2 * arrGet + eEq + 2 * case) _ _ _ (fun k _ ↦ by
        rw [Pcs.Whir.Sound.badCols.c0.lam0.lam0.price_eq]
        split <;> link_norm <;> link_omega)]
    rw [List.length_finRange]
    bound_ops
    link_norm
    link_omega)]

theorem checkStage_le {n m : ℕ} (hm : m < 61) (QA V : AV) (cols : List (Fin n))
    (hs : cols.length < 2 ^ 62) :
    Pcs.Whir.Sound.checkStage.c0.price m QA cols V ≤ checkStageM m cols.length := by
  have hl : (Pcs.Whir.Sound.badCols m QA cols V).length ≤ cols.length := by
    unfold Pcs.Whir.Sound.badCols
    exact List.length_filter_le _ _
  have := length_le (Pcs.Whir.Sound.badCols m QA cols V) (by omega)
  rw [Pcs.Whir.Sound.checkStage.c0.price_eq, checkStageM]
  grw [badCols_le hm QA V cols]
  bound_ops
  split <;> link_norm <;> link_omega

theorem subsetAt_le {α : Type} (cols : List α) {c i : ℕ} (hc : c ≤ cols.length)
    (hs : cols.length < 2 ^ 62) (hi : i ≤ 4) :
    subsetAt.c0.price cols c i ≤ subsetAtM cols.length := by
  have : i * c ≤ 4 * cols.length := Nat.mul_le_mul hi hc
  rw [subsetAt.c0.price_eq, subsetAtM]
  bound_by [length_le, take_le, drop_le, append_le]
  rw [List.length_take] at *
  bound_ops
  split <;> link_norm <;> link_omega

theorem numSubsets_le {s d : ℕ} (hs : s < 2 ^ 62) (hd : d < 2 ^ 62) :
    numSubsets.c0.price s d ≤ 4 * word + body := by
  have := Nat.div_le_self d (s - (d + 1))
  rw [numSubsets.c0.price_eq]
  bound_ops
  link_norm
  link_omega

theorem firstNear_le {n N m z : ℕ} (interp : List (Fin n) → AV) (pinterp : List (Fin n) → ℕ)
    (hm : m < 61) (QA : AV) (cols : List (Fin n)) {c : ℕ} (hc : c ≤ cols.length)
    (hs : cols.length < 2 ^ 62)
    (hp : ∀ i, pinterp (subsetAt cols c i) ≤ erasureInterpM N m z + call 7 + body + capture cap) :
    ∀ r i, i + r ≤ 4 →
      firstNear.c0.price interp pinterp m QA cols c i r ≤ firstNearM N m cols.length z r
  | 0, i, _ => by rw [firstNear.c0.price_zero, firstNearM]; bound_ops; link_norm; link_omega
  | r + 1, i, h => by
    have ih := firstNear_le interp pinterp hm QA cols hc hs hp r (i + 1) (by omega)
    have := hp i
    have := subsetAt_le cols (i := i) hc hs (by omega)
    rw [firstNear.c0.price_succ, firstNearM]
    bound_by [checkStage_le hm QA]
    bound_ops
    unfold nearE
    generalize Pcs.Whir.Sound.checkStage m QA cols (interp (subsetAt cols c i)) = o
    cases o <;> (dsimp only; link_norm; link_omega)

theorem subsetDec_le {n N d m : ℕ} (interp : List (Fin n) → AV) (pinterp : List (Fin n) → ℕ)
    (hm : m < 61) (QA : AV) (cols : List (Fin n)) (hs : cols.length < 2 ^ 62) (hd : d < 2 ^ 62)
    (hr : numSubsets cols.length d ≤ 4)
    (hp : ∀ T : List (Fin n), T.length = d + 1 →
      pinterp T ≤ erasureInterpM N m (d + 1) + call 7 + body + capture cap) :
    subsetDec.c0.price interp pinterp d m QA cols ≤ subsetDecM N d m cols.length := by
  rw [subsetDec.c0.price_eq, subsetDecM]
  by_cases h3 : d + 3 ≤ cols.length
  · have := firstNear_le (N := N) (z := d + 1) interp pinterp hm QA cols
      (c := cols.length - (d + 1)) (by omega) hs
      (fun i ↦ hp _ (by rw [length_subsetAt (by omega)]; omega)) (numSubsets cols.length d) 0
      (by omega)
    have := length_le cols (by omega)
    have := numSubsets_le (s := cols.length) (d := d) hs (by omega)
    simp only [h3, ↓reduceIte]
    bound_ops
    link_norm
    link_omega
  · have := length_le cols (by omega)
    simp only [h3, ↓reduceIte]
    bound_ops
    link_norm
    link_omega

/-- **The erasure decoder** on `2^N` columns, where at most four subsets are tried. -/
theorem erasureDecWith_le (dc : Array K) {N d m : ℕ} (hN : N < 61) (hm : m < 61) (QA : AV)
    (cols : List (Fin (2 ^ N))) (hs : cols.length < 2 ^ 62) (hd : d < 2 ^ 58)
    (hr : numSubsets cols.length d ≤ 4) :
    LeanVM.Ram.Extractor.erasureDecWithC.price Pcs.Prover.hatTable dc (2 ^ N) d m QA cols ≤
      erasureDecWithM N d m cols.length := by
  have : 2 ^ N < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [LeanVM.Ram.Extractor.erasureDecWithC.price_eq, Nat.log2_two_pow, erasureDecWithM]
  grw [log2Rec_le 64 (2 ^ N) le_rfl this,
    subsetDec_le (n := 2 ^ N) (N := N) (d := d) (m := m) _ _ hm QA cols
    hs (by omega) hr (fun (T : List (Fin (2 ^ N))) hT ↦ by
      have := erasureInterp_le dc hN hm QA T
      rw [LeanVM.Ram.Extractor.erasureDecWithC.lam0.price_eq]
      rw [hT] at this
      link_norm
      link_omega)]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Ext

/-!
# Compiled prices within the models: the descent's decoder, the stack, the tables

* `pdecE_le`: the erasure decoder as the extractor passes it (`finishFLC`) within `pdE` at every
  round's threshold (`numSubsets_le_four`);
* `descRevF_fst`: a level's descent ends within its prefix folds' count;
* **`stackA_le`**: `stackAC.price μ v ≤ stackLanesM μ ≤ 2500·μ·2^μ`;
* **`tables_le`**: `hatTableC.price + derivConstsC.price ≤ 260325629`.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto Cost.Ram.Auto.Pcs.Whir.Fast _root_.Pcs.Whir.Fast
  _root_.LeanVM.Parameters _root_.Pcs.Parameters Common.Parameters
open _root_.Pcs.Whir.Sound (AV WhirTrace lvC)
open _root_.Pcs.Whir.Params (levelsOf codesOf)
open _root_.Pcs.Prover (hatTable)

public section

/-- The decoder's price as the extractor (`finishFLC`) passes it to the descent. -/
noncomputable abbrev pdecE (ht : Array (Array K)) (dc : Array K) :
    (n : ℕ) → ℕ → ℕ → AV → List (Fin n) → ℕ :=
  fun n d m a a₁ ↦ LeanVM.Ram.Extractor.finishFLC.lam0.price ht dc n d m a a₁ + capture 2

theorem lvC_bounds {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (lvC μ R i).1 + (lvC μ R i).2.1 ≤ 40 ∧ (lvC μ R i).2.2.1 ≤ 40 ∧ (lvC μ R i).2.2.2 < 2 ^ 40 := by
  obtain ⟨-, h1, h2, h3⟩ := lvC_small h i
  unfold lvC
  dsimp only
  split
  · exact ⟨h1, h2, h3⟩
  · decide

/-- **The decoder at level `i`'s rounds**: within `pdE` wherever the descent calls it. -/
theorem pdecE_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (i : ℕ) {m : ℕ} (hm : m < 61)
    (QA : AV) (cols : List (Fin (2 ^ NOf μ R i)))
    (h1 : 1 ≤ ℓOf μ R i) (hthr : (lvC μ R i).2.2.2 - (ℓOf μ R i - 1) ≤ cols.length)
    (hlen : cols.length ≤ 2 ^ NOf μ R i) :
    pdecE hatTable dc (2 ^ NOf μ R i) (dOf μ R i) m QA cols ≤ pdE (NOf μ R i) (dOf μ R i) m := by
  obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
  simp only [NOf, κOf, ROf, ℓOf, dOf] at *
  have h2N : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 :=
    Nat.pow_le_pow_right (by omega) hN
  have h2κ : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨eκ, eℓ, eA⟩ : (lvC μ R i).1 = (codesOf μ R i).κ ∧
      (lvC μ R i).2.2.1 = (codesOf μ R i).ℓ ∧ (lvC μ R i).2.2.2 = (codesOf μ R i).A := by
    rw [Pcs.Whir.Sound.lvC_eq]; exact ⟨rfl, rfl, rfl⟩
  have hr : numSubsets cols.length (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) ≤ 4 := by
    rw [eκ, eℓ]
    exact Pcs.Whir.Params.numSubsets_le_four h i 1 le_rfl (by omega)
      (s := cols.length) (by simp only [Pcs.Whir.Sound.LevelCode.thr]; omega)
  have := erasureDecWith_le dc (N := (lvC μ R i).1 + (lvC μ R i).2.1)
    (d := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) (m := m) (by omega) hm QA cols (by omega)
    (by omega) hr
  have := (erasureDecWithM_le ((lvC μ R i).1 + (lvC μ R i).2.1)
    (2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1) m cols.length).trans
    (erasureDecB_mono (N := (lvC μ R i).1 + (lvC μ R i).2.1) (m := m)
      (z := 2 ^ (lvC μ R i).1 - 1 + (lvC μ R i).2.2.1 + 1) hlen hr)
  simp only [pdecE]
  rw [LeanVM.Ram.Extractor.finishFLC.lam0.price_eq]
  unfold pdE
  link_norm
  link_omega

theorem length_foldsRev (n : ℕ) (OA : AV) :
    ∀ rs : List Pcs.Verifier.FoldRound, (foldsRev n OA rs).length = rs.length + 1
  | [] => rfl
  | r :: rs => by simp [foldsRev, length_foldsRev n OA rs]

theorem descRevF_fst (dec : Decoder) (n d A ℓ : ℕ) :
    ∀ (Ps : List AV) (m : ℕ) (VA : AV) (r : ℕ × AV), descRevF dec n d A ℓ Ps m VA = some r →
      r.1 ≤ m + Ps.length
  | P :: QA :: Ps, m, VA, r, h => by
    rw [descRevF] at h
    split at h
    · obtain ⟨TA, -, hT⟩ := Option.bind_eq_some_iff.mp h
      have := descRevF_fst dec n d A ℓ (QA :: Ps) (m + 1) TA r hT
      simp only [List.length_cons] at this ⊢
      omega
    · simp at h
  | [P], m, VA, r, h => by
    rw [descRevF] at h
    · cases h; simp
    · simp
  | [], m, VA, r, h => by
    rw [descRevF] at h
    · cases h; simp
    · simp

/-! ## The stack -/

/-- **The stack's lanes**, on `2^μ` rows, `16 ≤ μ ≤ 40`. -/
theorem stackA_le {μ : ℕ} (h1 : 16 ≤ μ) (h2 : μ ≤ 40) (VA : AV) :
    LeanVM.Ram.Extractor.stackAC.price μ VA ≤ stackLanesM μ := by
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 6 := ⟨μ - 6, by omega⟩
  have hk : 2 ^ k ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [Nat.pow_add]; ring
  rw [LeanVM.Ram.Extractor.stackAC.price_eq, stackLanesM, length_ofFnFrom, length_ofFnFrom]
  simp only [Pcs.laneBits, Nat.add_sub_cancel]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ 6) (c := stackLaneM k) (by omega) _ _ (fun u ↦ by
      rw [LeanVM.Ram.Extractor.stackAC.lam0.price_eq, length_ofFnFrom]
      simp only [List.length_map, Array.length_toList, Array.size_ofFn]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ k) (c := arrOfList 0 + 2 * arrGet + ctor 2)
          (by omega) _ _
          (fun v ↦ by
            rw [LeanVM.Ram.Extractor.stackAC.lam0.lam1.price_eq]; link_norm; link_omega),
        Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
          rw [LeanVM.Ram.Extractor.stackAC.lam0.lam0.price_eq]; link_norm; link_omega)]
      have := invStages_le (m := k) (by omega) (Pcs.Whir.Sound.limbArr 0
        (Array.ofFn fun v : Fin (2 ^ k) ↦ (VA.getD v #[]).getD u 0))
      simp only [Array.length_toList, Array.size_ofFn]
      bound_ops
      unfold stackLaneM novelInvM loopF mapArr
      link_norm
      link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (k + 6)) (c := 4 * word + arrOfList 0 + 2 * arrGet)
        (by omega) _ _
      (fun i ↦ by
        have := i.isLt
        have := Nat.div_le_self (i : ℕ) (2 ^ k)
        have := Nat.mod_le (i : ℕ) (2 ^ k)
        rw [LeanVM.Ram.Extractor.stackAC.lam1.price_eq]
        bound_ops
        link_norm
        link_omega)]
  bound_ops
  link_norm
  link_omega

/-! ## The tables -/

/-- **The tables**, built once. -/
theorem tables_le : LeanVM.Ram.Extractor.hatTableC.price + LeanVM.Ram.Extractor.derivConstsC.price ≤
    260325629 := by
  have := hatTable_le
  have := derivConsts_le
  rw [hatTableM_eq] at *
  rw [derivConstsM_eq] at *
  omega

end

end LeanVM.Ram.Price.Ext
