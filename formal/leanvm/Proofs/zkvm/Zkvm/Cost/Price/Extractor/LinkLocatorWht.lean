module

public import Zkvm.Cost.Extractor.CompiledTransforms
import Zkvm.Cost.Price.Extractor.LinkTransforms
public import Zkvm.Cost.Price.Extractor.LocatorWht
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# Compiled prices within the models: the locator's values by the transforms

`f.price ≤ fooM` (`Price/Extractor/LocatorWht.lean`) for the compiled `locWhtC`
(`Cost/Extractor/CompiledTransforms.lean`) and its callees, on `2^N` columns, `N < 61`, and points
below `2^64`: the indicator (`indList`, by induction on the halvings, the two halves' points adding
up to the points), the stages and transforms, the powers by squaring, the inputs and the
quotients. The counts of the counting transform stay below `2^N` (`cntFold_getD_le`), so its
sums and the powers' exponents are words.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto Pcs.Whir.Fast LeanVM.Parameters Common.Parameters
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Ram.Lang.Rewrite
open Cost.Ram.Lang.Rewrite (ofFnFrom)

public section

/-! ## The indicator -/

/-- **The indicator** of `z` points on `2^N` positions, with a halving's constants to spare. -/
theorem indList_le : ∀ (N : ℕ) (T : List ℕ), N < 64 → (∀ t ∈ T, t < 2 ^ 64) →
    indList.c0.price N T + indK ≤ indListM N T.length
  | 0, T, _, _ => by
    rw [indList.c0.price_eq]
    unfold indListM indA indB indLeaf indK
    cases T
    all_goals
      simp only [Nat.rec_zero, pow_zero, mul_one, mul_zero, zero_mul]
      bound_ops
      link_norm
      link_omega
  | N + 1, T, hN, hT => by
    set T0 := T.filter fun t ↦ !t.testBit N
    set T1 := T.filter fun t ↦ t.testBit N
    have h0 := indList_le N T0 (by omega) fun t ht ↦ hT t (List.mem_filter.mp ht).1
    have h1 := indList_le N T1 (by omega) fun t ht ↦ hT t (List.mem_filter.mp ht).1
    have hf0 : List.filter.c0.price (fun t ↦ !t.testBit N)
        (fun t ↦ indList.c0.lam0.price N t + capture 1) T ≤ loop T.length indE :=
      filter_le _ _ T fun t ht ↦ by
        have := testBit_le (hT t ht) (k := N) (by omega)
        rw [indList.c0.lam0.price_eq]
        unfold indE room
        link_norm
        link_omega
    have hf1 : List.filter.c0.price (fun t ↦ t.testBit N)
        (fun t ↦ indList.c0.lam1.price N t + capture 1) T ≤ loop T.length indE :=
      filter_le _ _ T fun t ht ↦ by
        have := testBit_le (hT t ht) (k := N) (by omega)
        rw [indList.c0.lam1.price_eq]
        unfold indE room
        link_norm
        link_omega
    have happ := append_le (indList N T1) (indList N T0)
    rw [length_indList] at happ
    rw [indList.c0.price_eq]
    simp only [show N < N + 1 by omega, ↓reduceIte]
    bound_ops
    unfold indListM at h0 h1 ⊢
    have hA : indA (N + 1) * T.length = indA N * T.length + 2 * (indE + step) * T.length := by
      unfold indA; ring
    have hB : indB (N + 1) = 2 * indB N + 2 * step * 2 ^ N := by unfold indB; ring
    have hz : indA N * T0.length + indA N * T1.length = indA N * T.length := by
      rw [List.length_eq_length_filter_add (l := T) fun t ↦ t.testBit N]; ring
    rw [hA, hB]
    unfold loop at hf0 hf1 happ
    unfold indK at h0 h1 ⊢
    generalize indA N * T0.length = a0 at *
    generalize indA N * T1.length = a1 at *
    generalize indA N * T.length = a at *
    generalize indB N = b at *
    generalize 2 ^ N = X at *
    generalize T.length = z at *
    unfold indE at *
    link_norm
    link_omega

/-! ## The transforms -/

/-- A counting stage on counts below `2^62`. -/
theorem cntStage_le {m s : ℕ} (hm : m < 61) (hs : s < m) (v : Array (ℕ × ℕ))
    (hv : ∀ j, (v.getD j (0, 0)).1 < 2 ^ 62 ∧ (v.getD j (0, 0)).2 < 2 ^ 62) :
    cntStage.c0.price m s v ≤ cntStageM m := by
  have : 2 ^ m ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [cntStage.c0.price_eq, cntStageM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ m) (c := cntE) (by omega) _ _ (fun p ↦ by
    have := p.isLt
    have := testBit_le (t := p) (k := s) (by omega) (by omega)
    have := hv (↑p - 2 ^ s)
    have := hv ↑p
    have := hv (↑p + 2 ^ s)
    rw [cntStage.c0.lam0.price_eq]
    bound_ops
    unfold cntE
    split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

/-- **The counting transform** on counts at most `1`. -/
theorem cntWht_le {m : ℕ} (hm : m < 61) (v : Array (ℕ × ℕ))
    (hv : ∀ j, (v.getD j (0, 0)).1 ≤ 1 ∧ (v.getD j (0, 0)).2 ≤ 1) :
    cntWht.c0.price m v ≤ cntWhtM m := by
  have hf := Sharp.foldl_le_inv (fun b s ↦ cntStage m s b)
    (fun b s ↦ cntWht.c0.lam0.price m b s + capture 1) (c := call 3 + cntStageM m + body)
    (fun x acc ↦ ∀ j, (acc.getD j (0, 0)).1 ≤ 2 ^ x ∧ (acc.getD j (0, 0)).2 ≤ 2 ^ x)
    (List.range m) v 0 (fun j ↦ by simpa using hv j) fun x acc s hx hs hP ↦ by
      rw [List.length_range] at hx
      have h60 : 2 ^ x ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨fun j ↦ ?_, ?_⟩
      · have := cntStage_getD_le (m := m) (s := s) acc hP j
        rw [pow_succ, mul_comm]
        exact this
      · have := cntStage_le hm (List.mem_range.mp hs) acc fun j ↦ by have := hP j; omega
        rw [cntWht.c0.lam0.price_eq]
        unfold room
        link_norm
        link_omega
  rw [List.length_range] at hf
  rw [cntWht.c0.price_eq, cntWhtM, whtM]
  grw [Sharp.rangeLoop_le (n := m) (by omega), hf]
  link_norm
  link_omega

/-- A multiplicative stage. -/
theorem mulStage_le {m s : ℕ} (hm : m < 61) (hs : s < m) (v : Array (K × K)) :
    mulStage.c0.price m s v ≤ mulStageM m := by
  have : 2 ^ m ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ s ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [mulStage.c0.price_eq, mulStageM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ m) (c := mulE) (by omega) _ _ (fun p ↦ by
    have := p.isLt
    have := testBit_le (t := p) (k := s) (by omega) (by omega)
    rw [mulStage.c0.lam0.price_eq]
    bound_ops
    unfold mulE
    split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

/-- **The multiplicative transform.** -/
theorem mulWht_le {m : ℕ} (hm : m < 61) (v : Array (K × K)) :
    mulWht.c0.price m v ≤ mulWhtM m := by
  rw [mulWht.c0.price_eq, mulWhtM, whtM]
  grw [Sharp.rangeLoop_le (n := m) (by omega),
    Sharp.foldl_le _ _ (fun _ ↦ call 3 + mulStageM m + body) _ _ fun b i hi ↦ by
      have := mulStage_le hm (List.mem_range.mp hi) b
      rw [mulWht.c0.lam0.price_eq]
      unfold room
      link_norm
      link_omega]
  rw [sum_map_range, sumTo_const]
  link_norm
  link_omega

/-! ## The inputs and the outputs -/

/-- The roots: `N` powers by squaring. -/
theorem rootRow_le {N : ℕ} (hN : N < 61) : rootRow.c0.price N ≤ rootRowM N := by
  rw [rootRow.c0.price_eq, rootRowM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := N) (c := rootE) (by omega) _ _ (fun b ↦ by
    have hb := b.isLt
    have : 2 ^ (b : ℕ) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ (64 - N) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have := powSq_le (K.ofBits (2 ^ (b : ℕ))) h2 le_rfl
    rw [rootRow.c0.lam0.price_eq]
    bound_ops
    unfold rootE powSqM at *
    link_norm
    link_omega)]
  link_norm
  link_omega

theorem domPairs_le {N : ℕ} (hN : N < 61) : domPairs.c0.price N ≤ domPairsM N := by
  have : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [domPairs.c0.price_eq, domPairsM, length_ofFnFrom]
  grw [rootRow_le hN, spanArr_le (rootRow N) (o := 0) (by omega) N (by omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := domE) (by omega) _ _ (fun q ↦ by
      have := q.isLt
      rw [domPairs.c0.lam0.price_eq]
      bound_ops
      unfold domE
      split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

theorem cntIn_le {N : ℕ} (hN : N < 61) (ind : Array Bool) : cntIn.c0.price N ind ≤ cntInM N := by
  have : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [cntIn.c0.price_eq, cntInM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := cntInE) (by omega) _ _ (fun j ↦ by
    rw [cntIn.c0.lam0.price_eq]
    unfold cntInE
    split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

/-- A pair to a power `e − o`, the counts at most `2^N`. -/
theorem powPair_le {N : ℕ} (hN : N < 61) (a : K × K) {e o : ℕ} (he : e ≤ 2 ^ N)
    (ho : o ≤ 2 ^ N) : powPair.c0.price a e o ≤ powPairM N := by
  have h60 : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.two_pow_pos N
  have h1 : e - o < 2 ^ (N + 1) := by rw [pow_succ]; omega
  have h2 : o - e < 2 ^ (N + 1) := by rw [pow_succ]; omega
  have := powSq_le a.1 h1 (by omega)
  have := powSq_le a.2 h1 (by omega)
  have := powSq_le a.1 h2 (by omega)
  have := powSq_le a.2 h2 (by omega)
  rw [powPair.c0.price_eq]
  bound_ops
  unfold powPairM powSqM
  split <;> link_norm <;> link_omega

theorem powIn_le {N : ℕ} (hN : N < 61) (H : Array (K × K)) (c : Array (ℕ × ℕ))
    (hc : ∀ k, (c.getD k (0, 0)).1 ≤ 2 ^ N ∧ (c.getD k (0, 0)).2 ≤ 2 ^ N) :
    powIn.c0.price N H c ≤ powInM N := by
  have : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [powIn.c0.price_eq, powInM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := powInE N) (by omega) _ _ (fun k ↦ by
    have := powPair_le hN (H.getD k (1, 1)) (hc k).1 (hc k).2
    rw [powIn.c0.lam0.price_eq]
    unfold powInE
    link_norm
    link_omega)]
  bound_ops
  link_norm
  link_omega

theorem quotients_le {N : ℕ} (hN : N < 61) (Q : Array (K × K)) :
    quotients.c0.price N Q ≤ quotientsM N := by
  have : 2 ^ N ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [quotients.c0.price_eq, quotientsM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := quotE) (by omega) _ _ (fun p ↦ by
    have := invItohTsujii_le (Q.getD p (1, 1)).2
    rw [quotients.c0.lam0.price_eq]
    unfold quotE
    link_norm
    link_omega)]
  bound_ops
  link_norm
  link_omega

/-! ## The locator's values -/

/-- **The locator's values by the transforms** on `2^N` columns through `z` points. -/
theorem locWht_le {N : ℕ} (hN : N < 61) (T : List ℕ) (hT : ∀ t ∈ T, t < 2 ^ 64) :
    LeanVM.Ram.Extractor.locWhtC.price N T ≤ locWhtM N T.length := by
  have hc : ∀ k, ((cntWht N (cntIn N (indList N T).toArray)).getD k (0, 0)).1 ≤ 2 ^ N ∧
      ((cntWht N (cntIn N (indList N T).toArray)).getD k (0, 0)).2 ≤ 2 ^ N :=
    cntFold_getD_le (m := N) (cntIn N (indList N T).toArray) (cntIn_getD_le N _) N
  have hind := indList_le N T (by omega) hT
  rw [LeanVM.Ram.Extractor.locWhtC.price_eq, locWhtM, length_indList]
  grw [cntIn_le hN, cntWht_le hN _ (cntIn_getD_le N _), domPairs_le hN, mulWht_le hN,
    powIn_le hN _ _ hc, mulWht_le hN, quotients_le hN]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Ext
