module

public import LeanVM.Ram.Extractor.CompiledDescent
public import LeanVM.Ram.Price.Extractor.LinkTransforms
public import LeanVM.Ram.Price.Extractor.Erasure

/-!
# Compiled prices within the models: the erasure decoder

`f.price ≤ fooM` (`Price/Extractor/Erasure.lean`) for the compiled erasure decoder
(`erasureDecWithC`, `Ram/Extractor/CompiledDescent.lean`) and its callees, on `2^N` columns and
`2^(m+1)` lanes, `N, m < 61`: the library's list functions (`length`, `take`, `drop`, `++`,
`filter`, `any`, `finRange`, `log2`), a limb's interpolation (`scaledVals`, `limbInterp`,
`laneLimb`), the locator's values (`locVals`), the word's (`erasureInterp`), the check
(`badCols`, `checkStage`), the subsets (`subsetAt`, `firstNear`, `subsetDec`).

**`erasureDecWith_le`**: `erasureDecWithC.price ht dc (2^N) d m QA cols ≤
erasureDecWithM N d m |cols|` where at most four subsets are tried.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Protocol.Whir.Fast LeanVM.Parameters
open LeanVM.Cost.Rewrite (ofFnFrom)
open LeanVM.Protocol.Whir.Sound (AV)

public section

/-! ## Lists -/

theorem length_le' {α : Type} : ∀ l : List α, l.length < 2 ^ 64 →
    List.length.c0.price l ≤ loop l.length 0
  | [], _ => by rw [List.length.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    simp only [List.length_cons] at h ⊢
    have := length_le' l (by omega)
    rw [List.length.c0.price_cons]
    bound_ops
    link_norm
    link_omega

theorem take_le' {α : Type} : ∀ (k : ℕ) (xs : List α), k ≤ xs.length → k < 2 ^ 64 →
    List.take.c0.price k xs ≤ loop k 0
  | 0, _, _, _ => by rw [List.take.c0.price_zero]; bound_ops; link_norm; link_omega
  | _ + 1, [], h, _ => by simp at h
  | k + 1, x :: xs, h, hk => by
    simp only [List.length_cons] at h
    have := take_le' k xs (by omega) (by omega)
    rw [List.take.c0.price_succ]
    bound_ops
    dsimp only
    link_norm
    link_omega

theorem drop_le' {α : Type} : ∀ (k : ℕ) (xs : List α), k ≤ xs.length → k < 2 ^ 64 →
    List.drop.c0.price k xs ≤ loop k 0
  | 0, _, _, _ => by rw [List.drop.c0.price_zero]; bound_ops; link_norm; link_omega
  | _ + 1, [], h, _ => by simp at h
  | k + 1, x :: xs, h, hk => by
    simp only [List.length_cons] at h
    have := drop_le' k xs (by omega) (by omega)
    rw [List.drop.c0.price_succ]
    bound_ops
    dsimp only
    link_norm
    link_omega

theorem append_le' {α : Type} (ys : List α) : ∀ xs : List α,
    List.append.c0.price xs ys ≤ loop xs.length 0
  | [] => by rw [List.append.c0.price_nil]; link_norm; link_omega
  | x :: xs => by
    have := append_le' ys xs
    rw [List.append.c0.price_cons, List.length_cons]
    link_norm
    link_omega

/-- `List.map`, the element `x` of the list costing at most `c`. -/
theorem map_le_of_mem {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pf x ≤ c + room) →
      List.map.c0.price f pf l ≤ l.length * (c + step) + (case + body)
  | [], _ => by rw [List.map.c0.price_nil]; simp
  | x :: l, h => by
    have := map_le_of_mem f pf l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have e : pf x + apply 1 + call 2 + ctor 2 + fields 2 + case + body ≤ c + step := by
      link_norm
      link_omega
    rw [List.map.c0.price_cons, List.length_cons, Nat.succ_mul]
    link_omega

theorem filter_le' {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} (h : ∀ x, pp x ≤ c + room) :
    ∀ l : List α, List.filter.c0.price p pp l ≤ loop l.length c
  | [] => by rw [List.filter.c0.price_nil]; link_norm; link_omega
  | x :: l => by
    have := filter_le' p pp h l
    have hx := h x
    rw [List.filter.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    cases p x <;> (dsimp only; link_norm; link_omega)

theorem any_le' {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} (h : ∀ x, pp x ≤ c + room) :
    ∀ l : List α, List.any.c0.price l p pp ≤ loop l.length c
  | [] => by rw [List.any.c0.price_nil]; link_norm; link_omega
  | x :: l => by
    have := any_le' p pp h l
    have hx := h x
    rw [List.any.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    split <;> link_norm <;> link_omega

theorem finRangeFrom_le' {n : ℕ} (hn : n < 2 ^ 64) :
    LeanVM.Cost.Rewrite.finRangeFrom.c0.price n 0 ≤ loop n 0 := by
  suffices ∀ k i, n - i = k → i ≤ n →
      LeanVM.Cost.Rewrite.finRangeFrom.c0.price n i + i * step ≤ n * step + last by
    have h := this n 0 (by omega) (by omega)
    clear this
    link_norm
    link_omega
  intro k
  induction k with
  | zero =>
    intro i hi hin
    obtain rfl : i = n := by omega
    rw [LeanVM.Cost.Rewrite.finRangeFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    bound_ops
    link_norm
    link_omega
  | succ k ih =>
    intro i hi hin
    have := ih (i + 1) (by omega) (by omega)
    rw [LeanVM.Cost.Rewrite.finRangeFrom.c0.price_eq]
    simp only [show i < n by omega, show n - (i + 1) < n - i by omega, ↓reduceDIte, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul] at this
    link_norm
    link_omega

theorem log2Rec_le' : ∀ k n, n < 2 ^ k → k ≤ 64 →
    LeanVM.Cost.Rewrite.log2Rec.c0.price n ≤ k * (word + step) + (word + 2 * case + body)
  | k, n, hn, hk => by
    rw [LeanVM.Cost.Rewrite.log2Rec.c0.price_eq]
    by_cases h2 : 2 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
        rcases k with _ | k
        · simp at hn; omega
        · simp⟩
      have hn2 : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      have ih := log2Rec_le' k (n / 2) hn2 (by omega)
      have hl : LeanVM.Cost.Rewrite.log2Rec (n / 2) ≤ n / 2 := by
        rw [← LeanVM.Cost.Rewrite.natLog2]; exact Nat.log2_le_self _
      have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [h2, show n / 2 < n by omega, ↓reduceIte]
      bound_ops
      rw [Nat.succ_mul]
      link_norm
      link_omega
    · simp only [h2, ↓reduceIte]
      bound_ops
      link_norm
      link_omega
termination_by k => k

/-! ## A limb -/

theorem scaledVals_le {N : ℕ} (hN : N < 61) (Lv dLv w : Array K) :
    scaledVals.c0.price N Lv dLv w ≤ scaledValsM N := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [scaledVals.c0.price_eq, scaledValsM, length_ofFnFrom']
  grw [ofFnFrom_le_const (n := 2 ^ N) (c := 3 * arrGet + word + case + call 1 + kInv + kmul)
    (by omega) _ _ (fun p ↦ by
      rw [scaledVals.c0.lam0.price_eq]
      bound_by [invItohTsujii_le]
      split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

theorem limbInterp_le (ht : Array (Array K)) (dc : Array K) {N : ℕ} (hN : N < 61)
    (Lv dLv w : Array K) : limbInterp.c0.price ht dc N Lv dLv w ≤ limbInterpM N := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [limbInterp.c0.price_eq, limbInterpM, length_ofFnFrom']
  grw [ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + letIn + word + case + kmul)
    (by omega) _ _ (fun p ↦ by
      rw [limbInterp.c0.lam0.price_eq]
      split <;> link_norm <;> link_omega)]
  bound_by [scaledVals_le hN, interp_le (m := N) (by omega), novelDeriv_le dc (m := N) (by omega),
    evalOn_le ht (m := N) (R := 0) (by omega)]
  bound_ops
  link_norm
  link_omega

theorem getInternal_le' {α : Type} : ∀ (l : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price l i ≤ 300 * i + 300
  | [], _, _ => by rw [List.get?Internal.c0.price_nil]; link_norm; link_omega
  | _ :: _, 0, _ => by
    rw [List.get?Internal.c0.price_cons]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    link_omega
  | _ :: l, i + 1, hi => by
    have := getInternal_le' l i (by omega)
    rw [List.get?Internal.c0.price_cons]
    simp only []
    bound_ops
    link_norm
    link_omega

theorem getD_pair_le (a b : K) (l : Fin 2) : List.getD.c0.price [a, b] l 0 ≤ 800 := by
  have := getInternal_le' [a, b] l (by omega)
  rw [List.getD.c0.price_eq]
  generalize ([a, b][(l : ℕ)]? : Option K) = o
  cases o <;> (dsimp only; link_norm; link_omega)

theorem laneLimb_le {N : ℕ} (hN : N < 61) (QA : AV) (k : ℕ) (l : Fin 2) :
    laneLimb.c0.price N QA k l ≤ laneLimbM N := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [laneLimb.c0.price_eq, laneLimbM, length_ofFnFrom']
  grw [ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + 2 * field + 2 * ctor 2 + loop 2 0)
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
    (hT : ∀ t ∈ T, t < 2 ^ 62) (hl : T.length < 2 ^ 62) :
    locVals.c0.price ht dc N T ≤ locValsM N T.length := by
  have : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [locVals.c0.price_eq, locValsM, length_ofFnFrom', List.length_map]
  grw [map_le_of_mem (c := word) _ _ T (fun t ht ↦ by
      have := hT t ht
      rw [locVals.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega),
    ofFnFrom_le_const (n := 2 ^ N) (c := arrGet) (by omega) _ _ (fun j ↦ by
      rw [locVals.c0.lam1.price_eq]; link_norm; link_omega)]
  have := locator_le ht (L := N) (by omega) (List.map K.ofBits T).toArray (by simp; omega)
  bound_by [evalOn_le ht (m := N) (R := 0) (by omega), novelDeriv_le dc (m := N) (by omega)]
  bound_ops
  link_norm
  link_omega

theorem erasureInterp_le (ht : Array (Array K)) (dc : Array K) {N m : ℕ} (hN : N < 61)
    (hm : m < 61) (QA : AV) (T : List (Fin (2 ^ N))) (hl : T.length < 2 ^ 62) :
    erasureInterp.c0.price ht dc (2 ^ N) N m QA T ≤ erasureInterpM N m T.length := by
  have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ (m + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [erasureInterp.c0.price_eq, erasureInterpM, length_ofFnFrom', length_ofFnFrom']
  grw [map_le' (c := 0) _ _ (fun x ↦ by
      rw [erasureInterp.c0.lam0.price_eq]; link_norm; link_omega),
    ofFnFrom_le_const (n := 2 ^ (m + 1)) (c := interpLaneM N) (by omega) _ _ (fun k ↦ by
      rw [erasureInterp.c0.lam1.price_eq, length_ofFnFrom']
      grw [ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + ctor 2) (by omega) _ _ (fun p ↦ by
        rw [LeanVM.Protocol.Whir.Sound.novelInvE.c0.lam2.price_eq]; link_norm; link_omega)]
      bound_by [laneLimb_le hN, limbInterp_le ht dc hN]
      rw [Fin.ofNat.c1.price_eq, Fin.ofNat.c1.price_eq]
      bound_ops
      unfold interpLaneM
      link_norm
      link_omega),
    ofFnFrom_le_const (n := 2 ^ N) (c := ofFn (2 ^ (m + 1)) (2 * arrGet)) (by omega) _ _
      (fun x ↦ by
        rw [erasureInterp.c0.lam2.price_eq, length_ofFnFrom']
        grw [ofFnFrom_le_const (n := 2 ^ (m + 1)) (c := 2 * arrGet) (by omega) _ _ (fun k ↦ by
          rw [erasureInterp.c0.lam2.lam0.price_eq]; link_norm; link_omega)]
        bound_ops
        link_norm
        link_omega)]
  have := locVals_le ht dc hN (T.map (·.val)) (fun t ht ↦ by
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
  grw [filter_le' (c := 2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word + 2 * call 2 +
      closure 3 + loop (2 ^ (m + 1)) 0 + loop (2 ^ (m + 1)) (2 * arrGet + eEq + 2 * case)) _ _
      (fun x ↦ by
    rw [LeanVM.Protocol.Whir.Sound.badCols.c0.lam0.price_eq]
    grw [finRangeFrom_le' (n := 2 ^ (m + 1)) (by omega),
      any_le' (c := 2 * arrGet + eEq + 2 * case) _ _ (fun k ↦ by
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
  have := length_le' (LeanVM.Protocol.Whir.Sound.badCols m QA cols V) (by omega)
  rw [LeanVM.Protocol.Whir.Sound.checkStage.c0.price_eq, checkStageM]
  grw [badCols_le hm QA V cols]
  bound_ops
  split <;> link_norm <;> link_omega

theorem subsetAt_le {α : Type} (cols : List α) {c i : ℕ} (hc : c ≤ cols.length)
    (hs : cols.length < 2 ^ 62) (hi : i ≤ 4) :
    subsetAt.c0.price cols c i ≤ subsetAtM cols.length := by
  have : i * c ≤ 4 * cols.length := Nat.mul_le_mul hi hc
  rw [subsetAt.c0.price_eq, subsetAtM]
  bound_by [length_le', take_le', drop_le', append_le']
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
    generalize LeanVM.Protocol.Whir.Sound.checkStage m QA cols (interp (subsetAt cols c i)) = o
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
    have := length_le' cols (by omega)
    have := numSubsets_le (s := cols.length) (d := d) hs (by omega)
    simp only [h3, ↓reduceIte]
    bound_ops
    link_norm
    link_omega
  · have := length_le' cols (by omega)
    simp only [h3, ↓reduceIte]
    bound_ops
    link_norm
    link_omega

/-- **The erasure decoder** on `2^N` columns, where at most four subsets are tried. -/
theorem erasureDecWith_le (ht : Array (Array K)) (dc : Array K) {N d m : ℕ} (hN : N < 61)
    (hm : m < 61) (QA : AV) (cols : List (Fin (2 ^ N))) (hs : cols.length < 2 ^ 62)
    (hd : d < 2 ^ 61) (hr : numSubsets cols.length d ≤ 4) :
    LeanVM.Ram.Extractor.erasureDecWithC.price ht dc (2 ^ N) d m QA cols ≤
      erasureDecWithM N d m cols.length := by
  have : 2 ^ N < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [LeanVM.Ram.Extractor.erasureDecWithC.price_eq, Nat.log2_two_pow, erasureDecWithM]
  grw [log2Rec_le' 64 (2 ^ N) this le_rfl,
    subsetDec_le (n := 2 ^ N) (N := N) (d := d) (m := m) _ _ hm QA cols hs (by omega) hr
    (fun (T : List (Fin (2 ^ N))) hT ↦ by
      have hl : T.length < 2 ^ 62 := by omega
      have := erasureInterp_le ht dc hN hm QA T hl
      rw [LeanVM.Ram.Extractor.erasureDecWithC.lam0.price_eq]
      rw [hT] at this
      link_norm
      link_omega)]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Ext
