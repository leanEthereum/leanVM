module

public import Zkvm.Cost.Extractor.CompiledDescent
public import Zkvm.Cost.Price.Extractor.LinkTransforms
public import Zkvm.Cost.Price.Extractor.Erasure
import Pcs.ToMathlib.Array
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within the models: the erasure decoder

`f.price ≤ fooM` (`Price/Extractor/Erasure.lean`) for the compiled erasure decoder
(`erasureDecWithC`, `Zkvm/Cost/Extractor/CompiledDescent.lean`) and its callees, on `2^N` columns and
`2^(m+1)` lanes, `N, m < 61`: the library's list functions (`length`, `take`, `drop`, `++`,
`filter`, `any`, `finRange`, `log2`), a limb's interpolation (`scaledVals`, `limbInterp`,
`laneLimb`), the locator's values (`locVals`), the word's (`erasureInterp`), the check
(`badCols`, `checkStage`), the subsets (`subsetAt`, `firstNear`, `subsetDec`).

`scaledVals` inverts only where the locator's values vanish: at most `|T|` points
(`card_locVals_zero`, the locator being `∏_{t ∈ T} (X − x_t)` on the twiddles of `hatTable`).

**`erasureDecWith_le`**: `erasureDecWithC.price hatTable dc (2^N) d m QA cols ≤
erasureDecWithM N d m |cols|` where at most four subsets are tried.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Protocol.Whir.Fast LeanVM.Parameters
open LeanVM.Ram.Lang.Rewrite (ofFnFrom)
open LeanVM.Protocol.Whir.Sound (AV)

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
`∏_{t ∈ T} (X − x_t)`, of degree `|T|`, at distinct points. -/
theorem card_locVals_zero (dc : Array K) {N : ℕ} (hN : N ≤ 64) (T : List ℕ)
    (hT : T.length < 2 ^ 63) :
    ((Finset.range (2 ^ N)).filter fun p ↦
      (locVals LeanVM.Prover.hatTable dc N T).1.getD p 0 = 0).card ≤ T.length := by
  classical
  set ℓ := T.length.log2 + 1
  have hℓT : T.length < 2 ^ ℓ := Nat.lt_log2_self
  have hℓ : ℓ < 64 := by
    rcases Nat.eq_zero_or_pos T.length with h0 | h0
    · simp [ℓ, h0]
    · have := (Nat.log2_lt h0.ne').mpr hT
      omega
  set pts := (T.map K.ofBits).toArray
  set P : Polynomial K := ∏ i ∈ Finset.range pts.size, (Polynomial.X - Polynomial.C (pts.getD i 0))
  have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = T.length := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp [pts]
  have hloc : novelPoly (locator LeanVM.Prover.hatTable ℓ pts) = P :=
    novelPoly_locator hℓ (by simpa [pts] using hℓT.le)
  have hc : novelPoly (Array.ofFn (n := 2 ^ ℓ) fun j ↦
      (locator LeanVM.Prover.hatTable ℓ pts).getD j 0) = P := by
    rw [← hloc]
    refine novelPoly_congr fun j ↦ ?_
    rcases lt_or_ge j (2 ^ ℓ) with hj | hj
    · rw [Array.getD_ofFn _ hj]
    · rw [getD_eq_zero_of_size_le (by simpa using hj)]
      refine (getD_eq_zero_of_degree_lt ((size_locator_le hℓ _).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_ hj).symm
      rw [hloc, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact_mod_cast hℓT
  have hv : ∀ p < 2 ^ N, (locVals LeanVM.Prover.hatTable dc N T).1.getD p 0 =
      P.eval (K.ofBits p) := fun p hp ↦ by
    simp only [locVals]
    rw [evalOn_getD (by omega) (by simp) (hp.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      hc]
  calc _ ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn K.ofBits
        (fun p hp ↦ by
          obtain ⟨hp, h0⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_range] at hp
          rw [hv p hp] at h0
          simpa [Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero] using h0)
        fun a ha b hb h ↦ K.ofBits_injOn
          ((Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans_le
            (Nat.pow_le_pow_right two_pos hN))
          ((Finset.mem_range.mp (Finset.mem_filter.mp hb).1).trans_le
            (Nat.pow_le_pow_right two_pos hN)) h
    _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    _ = T.length := hdeg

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
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + 2 * field + 2 * ctor 2 + loop 2 0)
    (by omega) _ _ (fun p ↦ by
      rw [laneLimb.c0.lam0.price_eq]
      bound_by [getD_pair_le]
      link_norm
      link_omega)]
  bound_ops
  link_norm
  link_omega

/-! ## The word -/

theorem locVals_le (ht : Array (Array K)) (dc : Array K) {N : ℕ} (hN : N < 61) (T : List ℕ)
    (hT : ∀ t ∈ T, t < 2 ^ 62) (hl : T.length < 2 ^ 59) :
    locVals.c0.price ht dc N T ≤ locValsM N (T.length.log2 + 1) T.length := by
  have hL : T.length.log2 + 1 < 61 := by
    rcases Nat.eq_zero_or_pos T.length with h0 | h0
    · simp [h0]
    · have := (Nat.log2_lt h0.ne').mpr hl
      omega
  have : 2 ^ (T.length.log2 + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [locVals.c0.price_eq, locValsM, length_ofFnFrom, List.length_map]
  grw [Sharp.map_le (c := word) _ _ T (fun t ht ↦ by
      have := hT t ht
      rw [locVals.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (T.length.log2 + 1)) (c := arrGet) (by omega) _ _ (fun j ↦ by
      rw [locVals.c0.lam1.price_eq]; link_norm; link_omega),
    length_le T (by omega), log2Rec_le 64 T.length le_rfl (by omega)]
  have := locator_le ht (L := T.length.log2 + 1) hL (List.map K.ofBits T).toArray
    (by simp; omega)
  simp only [List.size_toArray, List.length_map] at this
  bound_by [evalOn_le ht (m := T.length.log2 + 1) (R := N - (T.length.log2 + 1)) (by omega),
    novelDeriv_le dc (m := T.length.log2 + 1) (by omega)]
  bound_ops
  link_norm
  link_omega

theorem erasureInterp_le (dc : Array K) {N m : ℕ} (hN : N < 61) (hm : m < 61) (QA : AV)
    (T : List (Fin (2 ^ N))) (hl : T.length < 2 ^ 59) :
    erasureInterp.c0.price LeanVM.Prover.hatTable dc (2 ^ N) N m QA T ≤
      erasureInterpM N (T.length.log2 + 1) m T.length := by
  have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ (m + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hz := card_locVals_zero dc (N := N) (by omega) (T.map (·.val)) (by simp; omega)
  rw [List.length_map] at hz
  rw [erasureInterp.c0.price_eq, erasureInterpM, length_ofFnFrom, length_ofFnFrom]
  grw [Sharp.map_le (c := 0) _ _ _ (fun x _ ↦ by
      rw [erasureInterp.c0.lam0.price_eq]; link_norm; link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (m + 1)) (c := interpLaneM N T.length)
        (by omega) _ _ (fun k ↦ by
      rw [erasureInterp.c0.lam1.price_eq, length_ofFnFrom]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + ctor 2)
          (by omega) _ _ (fun p ↦ by
        rw [LeanVM.Protocol.Whir.Sound.novelInvE.c0.lam2.price_eq]; link_norm; link_omega)]
      bound_by [laneLimb_le hN, limbInterp_le (z := T.length) LeanVM.Prover.hatTable dc hN _ _ _ hz]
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
  have := locVals_le LeanVM.Prover.hatTable dc hN (T.map (·.val)) (fun t ht ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht; omega) (by simpa using hl)
  rw [List.length_map] at this
  bound_ops
  link_norm
  link_omega

/-! ## The check and the subsets -/

theorem badCols_le {n m : ℕ} (hm : m < 61) (QA V : AV) (cols : List (Fin n)) :
    LeanVM.Protocol.Whir.Sound.badCols.c0.price m QA cols V ≤ badColsM m cols.length := by
  have : 2 ^ (m + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [LeanVM.Protocol.Whir.Sound.badCols.c0.price_eq, badColsM]
  grw [filter_le (c := 2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word + 2 * call 2 +
      closure 3 + loop (2 ^ (m + 1)) 0 + loop (2 ^ (m + 1)) (2 * arrGet + eEq + 2 * case)) _ _ _
      (fun x _ ↦ by
    rw [LeanVM.Protocol.Whir.Sound.badCols.c0.lam0.price_eq]
    grw [finRangeFrom_le (n := 2 ^ (m + 1)) (by omega) _ 0 (Nat.sub_zero _),
      any_le (c := 2 * arrGet + eEq + 2 * case) _ _ _ (fun k _ ↦ by
        rw [LeanVM.Protocol.Whir.Sound.badCols.c0.lam0.lam0.price_eq]
        split <;> link_norm <;> link_omega)]
    rw [List.length_finRange]
    bound_ops
    link_norm
    link_omega)]

theorem checkStage_le {n m : ℕ} (hm : m < 61) (QA V : AV) (cols : List (Fin n))
    (hs : cols.length < 2 ^ 62) :
    LeanVM.Protocol.Whir.Sound.checkStage.c0.price m QA cols V ≤ checkStageM m cols.length := by
  have hl : (LeanVM.Protocol.Whir.Sound.badCols m QA cols V).length ≤ cols.length := by
    unfold LeanVM.Protocol.Whir.Sound.badCols
    exact List.length_filter_le _ _
  have := length_le (LeanVM.Protocol.Whir.Sound.badCols m QA cols V) (by omega)
  rw [LeanVM.Protocol.Whir.Sound.checkStage.c0.price_eq, checkStageM]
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

theorem firstNear_le {n N L m z : ℕ} (interp : List (Fin n) → AV) (pinterp : List (Fin n) → ℕ)
    (hm : m < 61) (QA : AV) (cols : List (Fin n)) {c : ℕ} (hc : c ≤ cols.length)
    (hs : cols.length < 2 ^ 62)
    (hp : ∀ i, pinterp (subsetAt cols c i) ≤ erasureInterpM N L m z + call 7 + body + capture cap) :
    ∀ r i, i + r ≤ 4 →
      firstNear.c0.price interp pinterp m QA cols c i r ≤ firstNearM N L m cols.length z r
  | 0, i, _ => by rw [firstNear.c0.price_zero, firstNearM]; bound_ops; link_norm; link_omega
  | r + 1, i, h => by
    have ih := firstNear_le interp pinterp hm QA cols hc hs hp r (i + 1) (by omega)
    have := hp i
    have := subsetAt_le cols (i := i) hc hs (by omega)
    rw [firstNear.c0.price_succ, firstNearM]
    bound_by [checkStage_le hm QA]
    bound_ops
    unfold nearE
    generalize LeanVM.Protocol.Whir.Sound.checkStage m QA cols (interp (subsetAt cols c i)) = o
    cases o <;> (dsimp only; link_norm; link_omega)

theorem subsetDec_le {n N L d m : ℕ} (interp : List (Fin n) → AV) (pinterp : List (Fin n) → ℕ)
    (hm : m < 61) (QA : AV) (cols : List (Fin n)) (hs : cols.length < 2 ^ 62) (hd : d < 2 ^ 62)
    (hr : numSubsets cols.length d ≤ 4)
    (hp : ∀ T : List (Fin n), T.length = d + 1 →
      pinterp T ≤ erasureInterpM N L m (d + 1) + call 7 + body + capture cap) :
    subsetDec.c0.price interp pinterp d m QA cols ≤ subsetDecM N L d m cols.length := by
  rw [subsetDec.c0.price_eq, subsetDecM]
  by_cases h3 : d + 3 ≤ cols.length
  · have := firstNear_le (N := N) (L := L) (z := d + 1) interp pinterp hm QA cols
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
    LeanVM.Ram.Extractor.erasureDecWithC.price LeanVM.Prover.hatTable dc (2 ^ N) d m QA cols ≤
      erasureDecWithM N d m cols.length := by
  have : 2 ^ N < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [LeanVM.Ram.Extractor.erasureDecWithC.price_eq, Nat.log2_two_pow, erasureDecWithM]
  grw [log2Rec_le 64 (2 ^ N) le_rfl this,
    subsetDec_le (n := 2 ^ N) (N := N) (L := (d + 1).log2 + 1) (d := d) (m := m) _ _ hm QA cols
    hs (by omega) hr (fun (T : List (Fin (2 ^ N))) hT ↦ by
      have := erasureInterp_le dc hN hm QA T (by omega)
      rw [LeanVM.Ram.Extractor.erasureDecWithC.lam0.price_eq]
      rw [hT] at this
      link_norm
      link_omega)]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Ext
