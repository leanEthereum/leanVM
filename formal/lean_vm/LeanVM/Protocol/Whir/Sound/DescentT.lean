module

public import LeanVM.Protocol.Whir.Sound.Descent
public import LeanVM.Protocol.Whir.Sound.Newton
public import LeanVM.Protocol.Whir.Sound.DescentV
import LeanVM.Prover.Ntt
public import Statement.Prover.Ntt

/-!
# The descent over arrays

The descent of a good trace in the form the extractor runs: columns as arrays, a round's tuple
interpolated on its agreement set. In order:

* the decoder by interpolation (`interpDecoder`);
* the same over values (`interpDecV`, `interpDecV_eq`);
* the descent over arrays (`foldsCA_getD`, `agreeA_eq`, `interpDecA_eq`);
* the step up a level over arrays (`upAtA_eq`, `polyOfAtH_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

@[expose] public section

/-!
## The decoder by interpolation

`interpDecoder`: on a set `S` of more than `d` columns, each lane is interpolated (`Newton.nForm`)
on the first `d + 1` columns of `S`; if the tuple agrees with the word on all of `S`, it is the
output. A tuple of degree at most `d` agreeing on `S` agrees on the window, so it is the
interpolant (`interpT_eq`).
-/

section

open LeanVM.Parameters Polynomial Newton

variable {n m : ℕ}

/-- The columns of `S`, in increasing order. -/
def colsOf (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)

theorem nodup_colsOf (S : Finset (Fin n)) : (colsOf S).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_colsOf {S : Finset (Fin n)} {x : Fin n} : x ∈ colsOf S ↔ x ∈ S := by
  simp [colsOf]

theorem length_colsOf (S : Finset (Fin n)) : (colsOf S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (nodup_colsOf S)]
  congr 1
  ext x
  simp [mem_colsOf]

/-- The window: the first `d + 1` columns of `S`, in increasing order. -/
def window (d : ℕ) (S : Finset (Fin n)) : List (Fin n) := (colsOf S).take (d + 1)

/-- Lane `v`'s points on the window. -/
def winPts (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E) (S : Finset (Fin n))
    (v : Fin (m + 1) → Bool) : List (E × E) :=
  (window d S).map fun x ↦ (dom x, Q v x)

/-- The tuple interpolated on the window. -/
noncomputable def interpT (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : (Fin (m + 1) → Bool) → E[X] :=
  fun v ↦ nP (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2

open Classical in
/-- **Decoding by interpolation**: every lane interpolated on the window, the tuple kept if it
agrees with the word on all of `S`. -/
noncomputable def interpDec (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : Option ((Fin (m + 1) → Bool) → E[X]) :=
  if d + 1 ≤ S.card ∧ S ⊆ agreeT dom (interpT dom d Q S) Q then some (interpT dom d Q S) else none

theorem length_window {d : ℕ} {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) :
    (window d S).length = d + 1 := by
  rw [window, List.length_take, length_colsOf]; omega

theorem nodup_window (d : ℕ) (S : Finset (Fin n)) : (window d S).Nodup :=
  (nodup_colsOf S).sublist (List.take_sublist _ _)

theorem nodup_winPts (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) (v : Fin (m + 1) → Bool) : ((winPts dom d Q S v).map (·.1)).Nodup := by
  rw [winPts, List.map_map]
  exact (nodup_window d S).map dom.injective

/-- The interpolant has degree at most `d`. -/
theorem degLE_interpT (dom : Fin n ↪ E) {d : ℕ} (Q : (Fin (m + 1) → Bool) → Fin n → E)
    {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) : DegLE d (interpT dom d Q S) := fun v ↦ by
  have hl : (nForm (winPts dom d Q S v)).2.length = d + 1 := by
    rw [(nForm_fst _).2, winPts, List.length_map, length_window hS]
  have := natDegree_nP (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2
  rw [hl] at this
  show (nP (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2).natDegree ≤ d
  omega

/-- The interpolant agrees with the word on the window. -/
theorem window_sub_agreeT (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : (window d S).toFinset ⊆ agreeT dom (interpT dom d Q S) Q := by
  intro x hx
  rw [mem_agreeT]
  intro v
  exact nForm_eval (winPts dom d Q S v) (nodup_winPts dom d Q S v) (dom x, Q v x)
    (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩)

/-- **A tuple agreeing on `S` is the interpolant.** -/
theorem interpT_eq (dom : Fin n ↪ E) {d : ℕ} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {S : Finset (Fin n)} (hS : d + 1 ≤ S.card) {T : (Fin (m + 1) → Bool) → E[X]}
    (hT : DegLE d T) (hsub : S ⊆ agreeT dom T Q) : interpT dom d Q S = T := by
  have hw : (window d S).toFinset.card = d + 1 := by
    rw [List.toFinset_card_of_nodup (nodup_window d S), length_window hS]
  refine exact_unique (S := (window d S).toFinset) hw.ge (degLE_interpT dom Q hS) hT
    (window_sub_agreeT dom d Q S) fun x hx ↦ hsub ?_
  exact mem_colsOf.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))

/-- **The decoder by interpolation.** -/
noncomputable def interpDecoder : ExactDecoder where
  dec dom d Q S := interpDec dom d Q S
  sound dom d Q S T h := by
    unfold interpDec at h
    split_ifs at h with h0
    rw [Option.some.injEq] at h
    exact h ▸ ⟨degLE_interpT dom Q h0.1, h0.2⟩
  complete dom d Q S T hS hT hsub := by
    have heq := interpT_eq dom hS hT hsub
    unfold interpDec
    rw [ite_eq_left ⟨hS, heq ▸ hsub⟩]
    rfl

end

/-!
## Decoding by interpolation over values

`interpDecV`: `interpDec`, each interpolated lane evaluated on the domain from its Newton form
(`Newton.nEval`), the tuple kept if it agrees with the word on all of `S`. It is `interpDec`,
evaluated (`interpDecV_eq`), so a decoder over values (`interpValsDecoder`).
-/

section

open LeanVM.Parameters Polynomial Newton

variable {n m : ℕ}

/-- **Decoding by interpolation over values.** -/
def interpDecV (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : Option ((Fin (m + 1) → Bool) → Fin n → E) :=
  if d + 1 ≤ S.card then
    if ∀ x ∈ S, ∀ v, nEval (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2 (dom x) =
        Q v x then
      some fun v x ↦ nEval (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2 (dom x)
    else none
  else none

theorem nEval_interp (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) (v : Fin (m + 1) → Bool) (z : E) :
    nEval (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2 z =
      (interpT dom d Q S v).eval z := by
  rw [interpT, nEval_eq]
  rw [(nForm_fst _).1, (nForm_fst _).2, List.length_map]
  omega

theorem interpDecV_eq (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : interpDecV dom d Q S = (interpDec dom d Q S).map (valsT dom) := by
  unfold interpDecV interpDec
  simp only [nEval_interp]
  by_cases hS : d + 1 ≤ S.card
  · have hiff : (∀ x ∈ S, ∀ v, (interpT dom d Q S v).eval (dom x) = Q v x) ↔
        S ⊆ agreeT dom (interpT dom d Q S) Q :=
      ⟨fun h x hx ↦ (mem_agreeT _ _ _ _).mpr (h x hx), fun h x hx ↦ (mem_agreeT _ _ _ _).mp (h hx)⟩
    rw [ite_eq_left hS]
    by_cases hc : ∀ x ∈ S, ∀ v, (interpT dom d Q S v).eval (dom x) = Q v x
    · rw [ite_eq_left hc, ite_eq_left ⟨hS, hiff.mp hc⟩]
      rfl
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc (hiff.mpr h.2)]
      rfl
  · rw [ite_eq_right hS, ite_eq_right fun h ↦ hS h.1]
    rfl

/-- **Decoding by interpolation over values**, a decoder over values. -/
def interpValsDecoder : ValsDecoder interpDecoder := ⟨interpDecV, interpDecV_eq⟩

end

/-!
## The descent over arrays

A tuple of `2^m` lanes on `n` columns is held as an array of columns, each the array of its lanes'
values (`toAV`); the level's word and its folds are read through `getD` (`Rep`). On these:
the fold of a column (`foldCA`), the agreement set's columns (`agreeA`), decoding of a tuple by
interpolation (`interpDecA`), each equal to the function's (`foldsCA_getD`, `agreeA_eq`,
`interpDecA_eq`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Polynomial
open Newton

/-- Values held column by column. -/
abbrev AV := Array (Array E)

/-- A tuple's values, column by column, lane `k` the tuple's `(bitsEquiv m).symm k`. -/
def toAV (n m : ℕ) (f : (Fin m → Bool) → Fin n → E) : AV :=
  Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ m) ↦ f ((bitsEquiv m).symm k) x

/-- The array `A` holds `Q`: lane `u` of column `x` is `A[x][⟨u⟩]`. -/
def Rep {n m : ℕ} (A : AV) (Q : (Fin m → Bool) → Fin n → E) : Prop :=
  ∀ u x, Q u x = (A.getD x #[]).getD (bitsToNat u) 0

theorem bitsEquiv_symm_bitsToNat {m : ℕ} (u : Fin m → Bool) (h : bitsToNat u < 2 ^ m) :
    (bitsEquiv m).symm ⟨bitsToNat u, h⟩ = u := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (bitsEquiv_val u).symm

theorem rep_toAV {n m : ℕ} (f : (Fin m → Bool) → Fin n → E) : Rep (toAV n m f) f := by
  intro u x
  simp only [toAV, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
    Option.getD_some, bitsToNat_lt u]
  rw [bitsEquiv_symm_bitsToNat]

/-! ### Folds -/

/-- One fold of a column's lanes at `α`: lane `k` is `F + α (F + G)`, `F` and `G` the lanes `2k`
and `2k + 1`. -/
def foldCA (α : E) (o : Array E) : Array E :=
  Array.ofFn fun k : Fin ((o.size + 1) / 2) ↦
    let f := o.getD (2 * k) 0
    let g := o.getD (2 * k + 1) 0
    f + α * (f + g)

/-- The folds of a column. -/
def foldsCA (rounds : List E) (o : Array E) : Array E :=
  rounds.foldl (fun o α ↦ foldCA α o) o

theorem foldCA_getD (α : E) (o : Array E) (k : ℕ) :
    (foldCA α o).getD k 0 = foldC α (o.getD · 0) k := by
  unfold foldCA foldC
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split_ifs with hk
  · rfl
  · simp only [Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    simp

theorem foldsCA_getD : ∀ (rounds : List E) (o : Array E) (k : ℕ),
    (foldsCA rounds o).getD k 0 = foldsC rounds (o.getD · 0) k
  | [], o, k => rfl
  | α :: rounds, o, k => by
    unfold foldsCA foldsC
    rw [List.foldl_cons, List.foldl_cons]
    have := foldsCA_getD rounds (foldCA α o) k
    unfold foldsCA foldsC at this
    rw [this, show (fun x ↦ (foldCA α o).getD x 0) = foldC α (fun x ↦ o.getD x 0) from
      funext (foldCA_getD α o)]

/-- The folds of every column. -/
def foldsAA (n : ℕ) (rounds : List E) (O : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldsCA rounds (O.getD x #[])

theorem rep_foldsAA {n m : ℕ} (rounds : List E) {O : AV}
    {Ofun : ℕ → Fin n → E} (hO : ∀ j x, Ofun j x = (O.getD x #[]).getD j 0) :
    Rep (m := m) (foldsAA n rounds O) (rowsOf m (foldsA rounds Ofun)) := by
  intro u x
  simp only [rowsOf, foldsA, foldsAA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Fin.is_lt,
    ↓reduceDIte, Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?, foldsCA_getD]
  congr 1
  funext j
  rw [hO]
  simp [Array.getD_eq_getD_getElem?]

theorem bitsToNat_symm {m : ℕ} (k : Fin (2 ^ m)) : bitsToNat ((bitsEquiv m).symm k) = k := by
  rw [← bitsEquiv_val, Equiv.apply_symm_apply]

/-! ### The agreement set -/

/-- The columns where the tuple `VA` of `2^m` lanes agrees with the fold of the word `QA`. -/
def agreeA (n m : ℕ) (α : E) (VA QA : AV) : List (Fin n) :=
  (List.finRange n).filter fun (x : Fin n) ↦ (List.finRange (2 ^ m)).all fun k ↦
    (VA.getD x #[]).getD k 0 == (foldCA α (QA.getD x #[])).getD k 0

theorem foldQ_rep {n m : ℕ} (α : E) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (u : Fin m → Bool) (x : Fin n) :
    foldQ α Q u x = (foldCA α (QA.getD x #[])).getD (bitsToNat u) 0 := by
  rw [foldCA_getD, foldQ, foldC, hQ, hQ, bitsToNat_cons, bitsToNat_cons]
  simp only [Bool.toNat_true, Bool.toNat_false]
  rw [CharTwo.sub_eq_add]
  ring_nf

theorem agreeA_eq {n m : ℕ} (α : E) {VA QA : AV}
    {V : (Fin m → Bool) → Fin n → E} {Q : (Fin (m + 1) → Bool) → Fin n → E} (hV : Rep VA V)
    (hQ : Rep QA Q) : agreeA n m α VA QA = colsOf (agreeV V (foldQ α Q)) := by
  unfold agreeA colsOf
  refine List.filter_congr fun x _ ↦ ?_
  simp only [agreeV, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h u
    have := h ⟨bitsToNat u, bitsToNat_lt u⟩ (List.mem_finRange _)
    rw [beq_iff_eq] at this
    rw [hV, foldQ_rep α hQ]
    exact this
  · intro h k _
    have := h ((bitsEquiv m).symm k)
    rw [hV, foldQ_rep α hQ, bitsToNat_symm] at this
    exact beq_iff_eq.mpr this

/-! ### Decoding by interpolation over arrays -/

/-- Lane `k`'s points on the window, from the array. -/
def winPtsA {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (QA : AV) (cols : List (Fin n)) (k : ℕ) :
    List (E × E) :=
  (cols.take (d + 1)).map fun x ↦ (dom x, (QA.getD x #[]).getD k 0)

/-- **Decoding by interpolation over arrays**, of a word `QA` of `2^(m+1)` lanes on the columns
`cols` of the agreement set. -/
def interpDecA {n : ℕ} (dom : Fin n ↪ E) (d m : ℕ) (QA : AV) (cols : List (Fin n)) :
    Option AV :=
  if d + 1 ≤ cols.length then
    let fs := Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ nForm (winPtsA dom d QA cols k)
    let V := Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
      nEval (fs.getD k ([], [])).1 (fs.getD k ([], [])).2 (dom x)
    if cols.all fun (x : Fin n) ↦ (List.finRange (2 ^ (m + 1))).all fun k ↦
        (V.getD x #[]).getD k 0 == (QA.getD x #[]).getD k 0 then some V else none
  else none

theorem winPtsA_eq {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (S : Finset (Fin n))
    (v : Fin (m + 1) → Bool) : winPtsA dom d QA (colsOf S) (bitsToNat v) = winPts dom d Q S v := by
  unfold winPtsA winPts window
  refine List.map_congr_left fun x _ ↦ ?_
  rw [hQ]

theorem interpDecA_eq {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (S : Finset (Fin n)) :
    interpDecA dom d m QA (colsOf S) = (interpDecV dom d Q S).map (toAV n (m + 1)) := by
  have hfs : ∀ k : Fin (2 ^ (m + 1)), nForm (winPtsA dom d QA (colsOf S) k) =
      nForm (winPts dom d Q S ((bitsEquiv (m + 1)).symm k)) := fun k ↦ by
    rw [← winPtsA_eq dom d hQ S, bitsToNat_symm]
  unfold interpDecA interpDecV
  rw [length_colsOf]
  by_cases hS : d + 1 ≤ S.card
  · rw [ite_eq_left hS, ite_eq_left hS]
    have hV : (Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nEval ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
          nForm (winPtsA dom d QA (colsOf S) k)).getD k ([], [])).1
        ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
          nForm (winPtsA dom d QA (colsOf S) k)).getD k ([], [])).2 (dom x)) =
        toAV n (m + 1) fun v x ↦ nEval (nForm (winPts dom d Q S v)).1
          (nForm (winPts dom d Q S v)).2 (dom x) := by
      unfold toAV
      congr 1
      funext x
      congr 1
      funext k
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some,
        hfs]
    dsimp only
    rw [hV]
    have hrepV := rep_toAV (fun v x ↦ nEval (nForm (winPts dom d Q S v)).1
      (nForm (winPts dom d Q S v)).2 (dom x))
    have hall : ((colsOf S).all fun (x : Fin n) ↦ (List.finRange (2 ^ (m + 1))).all fun k ↦
        ((toAV n (m + 1) fun v x ↦ nEval (nForm (winPts dom d Q S v)).1
          (nForm (winPts dom d Q S v)).2 (dom x)).getD x #[]).getD k 0 ==
          (QA.getD x #[]).getD k 0) = true ↔
        ∀ x ∈ S, ∀ v, nEval (nForm (winPts dom d Q S v)).1 (nForm (winPts dom d Q S v)).2 (dom x) =
          Q v x := by
      rw [List.all_eq_true]
      refine ⟨fun h x hx v ↦ ?_, fun h x hx ↦ ?_⟩
      · have h1 := List.all_eq_true.mp (h x (mem_colsOf.mpr hx)) ⟨bitsToNat v, bitsToNat_lt v⟩
          (List.mem_finRange _)
        rw [beq_iff_eq] at h1
        have h2 := hrepV v x
        beta_reduce at h2
        rw [h2, hQ v x]
        exact h1
      · refine List.all_eq_true.mpr fun k _ ↦ beq_iff_eq.mpr ?_
        have h1 := hrepV ((bitsEquiv (m + 1)).symm k) x
        have h2 := hQ ((bitsEquiv (m + 1)).symm k) x
        beta_reduce at h1
        rw [bitsToNat_symm] at h1 h2
        rw [← h1, ← h2]
        exact h (x) (mem_colsOf.mp hx) _
    by_cases hc : ∀ x ∈ S, ∀ v, nEval (nForm (winPts dom d Q S v)).1
        (nForm (winPts dom d Q S v)).2 (dom x) = Q v x
    · simp only [hall.mpr hc, ite_eq_left hc, ↓reduceIte]
      rfl
    · simp only [show ¬ (_ = true) from fun h ↦ hc (hall.mp h), ite_eq_right hc, Bool.false_eq_true,
        ↓reduceIte, Option.map_none]
  · rw [ite_eq_right hS, ite_eq_right hS]
    rfl

/-! ### Within a level -/

/-- **The descent within a level, over arrays.** -/
def descendRoundsA {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) (OA : AV)
    (rs : List E) (m : ℕ) (VA : AV) : Option (ℕ × AV) :=
  match _h : rs.getLast? with
  | none => some (m, VA)
  | some α =>
    let QA := foldsAA n rs.dropLast OA
    let cols := agreeA n m α VA QA
    if A ≤ cols.length then
      (interpDecA dom d m QA cols).bind fun TA ↦ descendRoundsA dom d A OA rs.dropLast (m + 1) TA
    else none
termination_by rs.length
decreasing_by
  have : rs ≠ [] := fun h0 ↦ by simp [h0] at _h
  simp only [List.length_dropLast]
  have := List.length_pos_of_ne_nil this
  omega

theorem descendRoundsA_nil {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) (OA : AV) (m : ℕ)
    (VA : AV) : descendRoundsA dom d A OA [] m VA = some (m, VA) := by
  rw [descendRoundsA]; rfl

theorem descendRoundsA_concat {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) (OA : AV)
    (rs : List E) (α : E) (m : ℕ) (VA : AV) :
    descendRoundsA dom d A OA (rs ++ [α]) m VA =
      if A ≤ (agreeA n m α VA (foldsAA n rs OA)).length then
        (interpDecA dom d m (foldsAA n rs OA) (agreeA n m α VA (foldsAA n rs OA))).bind
          fun TA ↦ descendRoundsA dom d A OA rs (m + 1) TA
      else none := by
  rw [descendRoundsA]
  split
  · rename_i h; simp at h
  · rename_i α' h
    simp only [List.getLast?_concat, Option.some.injEq] at h
    subst h
    simp only [List.dropLast_concat]

/-- A tuple's values as arrays, with its lane count. -/
def toAVS {n : ℕ} (T : Σ k, (Fin k → Bool) → Fin n → E) : ℕ × AV := (T.1, toAV n T.1 T.2)

/-- **The descent within a level over arrays is the descent over values**, decoding by
interpolation. -/
theorem descendRoundsA_eq {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) {OA : AV}
    {O : ℕ → Fin n → E} (hO : ∀ j x, O j x = (OA.getD x #[]).getD j 0) :
    ∀ (rs : List E) (m : ℕ) (V : (Fin m → Bool) → Fin n → E),
      descendRoundsA dom d A OA rs m (toAV n m V) =
        (descendRoundsV interpValsDecoder dom d A O rs m V).map toAVS := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro m V
    rw [descendRoundsA_nil, descendRoundsV_nil]
    rfl
  | append_singleton rs α ih =>
    intro m V
    have hQ := rep_foldsAA (m := m + 1) rs hO
    rw [descendRoundsA_concat, descendRoundsV_concat, agreeA_eq α (rep_toAV V) hQ,
      length_colsOf]
    split_ifs
    · rw [interpDecA_eq dom d hQ]
      show (Option.map _ (interpDecV dom d _ _)).bind _ =
        Option.map toAVS ((interpDecV dom d _ _).bind _)
      rcases interpDecV dom d (rowsOf (m + 1) (foldsA rs O))
        (agreeV V (foldQ α (rowsOf (m + 1) (foldsA rs O)))) with _ | T
      · rfl
      · exact ih (m + 1) T
    · rfl

end

/-!
## The step up a level over arrays

The step up a level (`upAt`) evaluates, on the level's domain, the message whose block `u` is
the next level's lane `u`'s message. Over arrays (`upAtA`): the messages by the inverse transform
(`novelInvE`), the message (`msgA`) evaluated by the additive NTT limb by limb (`Prover.ntt`,
`Prover.Enc.ntt_getD`). The final polynomial is evaluated from the table of `Ŵ_c` on the basis
(`Prover.hatAt`, `polyOfAtH`). Each is its form over values (`upAtA_eq`, `polyOfAtH_eq`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Prover Polynomial Finset

/-- `X_c(x_x)` from the table of `Ŵ_i` on the basis. -/
def novelAtH (c x : ℕ) : K := ∏ i ∈ range 64, if c.testBit i then hatAt i x else 1

/-- The polynomial of novel coefficients `cs` at `x_x`, from the table. -/
def polyOfAtH (cs : List E) (x : ℕ) : E :=
  ((List.range cs.length).map fun c ↦
    let a := cs.getD c 0
    let v := ofK (novelAtH c x)
    a * v).sum

theorem sum_range_eq_list (f : ℕ → E) : ∀ n, ∑ c ∈ range n, f c = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, sum_range_eq_list f n, List.range_succ, List.map_append, List.sum_append]
    simp

theorem novelAtH_eq (c x : ℕ) : novelAtH c x = novelAt c (K.ofBits x) := by
  unfold novelAtH novelAt
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Enc.hatAt_eq (mem_range.mp hi)]

theorem polyOfAtH_eq (cs : List E) (x : ℕ) : polyOfAtH cs x = polyOfAt cs (K.ofBits x) := by
  unfold polyOfAtH polyOfAt
  rw [sum_range_eq_list]
  simp only [novelAtH_eq]

/-- The message of the step up: entry `u + 2^m w` is entry `w` of the message of lane `u` of the
next level's tuple `VA'`, read off its first `2^κ'` columns. -/
def msgA (κ κ' m : ℕ) (VA' : AV) : Array E :=
  let inv := Array.ofFn fun u : Fin (2 ^ m) ↦
    novelInvE κ' (Array.ofFn fun v : Fin (2 ^ κ') ↦ (VA'.getD v #[]).getD u 0)
  Array.ofFn fun j : Fin (2 ^ κ) ↦ (inv.getD (j % 2 ^ m) #[]).getD (j / 2 ^ m) 0

/-- **The step up a level over arrays**: one lane on the `2^(κ+R)` columns. -/
def upAtA (κ κ' m R : ℕ) (VA' : AV) : AV :=
  let g := msgA κ κ' m VA'
  let tw := nttTwiddles (κ + R) κ
  let l0 := ntt tw κ R (g.map fun e ↦ e.limb 0)
  let l1 := ntt tw κ R (g.map fun e ↦ e.limb 1)
  let l2 := ntt tw κ R (g.map fun e ↦ e.limb 2)
  Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦ #[E.ofLimbs (l0.getD x 0) (l1.getD x 0) (l2.getD x 0)]

theorem toAV_zero {n : ℕ} (f : (Fin 0 → Bool) → Fin n → E) :
    toAV n 0 f = Array.ofFn fun x : Fin n ↦ #[f (fun i ↦ i.elim0) x] := by
  unfold toAV
  congr 1
  funext x
  have hc : ∀ k, (bitsEquiv 0).symm k = (fun i : Fin 0 ↦ i.elim0) := fun k ↦ funext fun i ↦ i.elim0
  simp only [hc]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

theorem limbArr_getD (i : Fin 3) (y : Array E) (j : ℕ) :
    (limbArr i y).getD j 0 = (y.getD j 0).limb i := by
  unfold limbArr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases y[j]? <;> simp [limb_zero]

theorem msgA_getD {κ' m : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (V' : (Fin m → Bool) → Fin n' → E)
    (p : Fin (m + κ') → Bool) :
    (msgA (m + κ') κ' m (toAV n' m V')).getD (bitsToNat p) 0 =
      joinMsg rfl (fun u w ↦ (novelInvE κ' (Array.ofFn fun v : Fin (2 ^ κ') ↦
        V' u (Fin.castLE hn' v))).getD (bitsToNat w) 0) p := by
  set u : Fin m → Bool := fun i ↦ p (Fin.castAdd κ' i)
  set w : Fin κ' → Bool := fun i ↦ p (Fin.natAdd m i)
  have hp : bitsToNat p = bitsToNat u + 2 ^ m * bitsToNat w := by
    rw [← bitsToNat_append]
    congr 1
    exact (Fin.append_castAdd_natAdd).symm
  have hu := bitsToNat_lt u
  have hmod : bitsToNat p % 2 ^ m = bitsToNat u := by
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdiv : bitsToNat p / 2 ^ m = bitsToNat w := by
    rw [hp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
  unfold msgA joinMsg
  simp only [Fin.cast_eq_self]
  rw [Enc.getD_ofFn _ _ _ (bitsToNat_lt p)]
  simp only [hmod, hdiv]
  rw [Enc.getD_ofFn _ _ _ hu]
  congr 2
  congr 1
  funext v
  have := rep_toAV V' u (Fin.castLE hn' v)
  rw [this]
  rfl

/-- **The step up a level over arrays is `upAt`.** -/
theorem upAtA_eq {κ' m R : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (h64 : m + κ' + R ≤ 64) (hR : 1 ≤ R)
    (V' : (Fin m → Bool) → Fin n' → E) :
    upAtA (m + κ') κ' m R (toAV n' m V') =
      toAV (2 ^ (m + κ' + R)) 0 fun _ x ↦ upAt κ' m hn' rfl V' (K.ofBits x) := by
  rw [toAV_zero]
  dsimp only [upAtA]
  refine congrArg Array.ofFn (funext fun x ↦ ?_)
  refine congrArg (fun z : E ↦ #[z]) ?_
  rw [Enc.ntt_getD (by omega) _ x.isLt, Enc.ntt_getD (by omega) _ x.isLt,
    Enc.ntt_getD (by omega) _ x.isLt]
  symm
  refine (ofLimbs_limb _).symm.trans ?_
  congr 1 <;>
  · rw [upAt, limb_sum, Complete.encKAt]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [limb_mul_ofK, ← limbArr, limbArr_getD, msgA_getD hn' V' p]

theorem upAtA_eq' {κ κ' m R : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (hκ : κ = m + κ')
    (h64 : κ + R ≤ 64) (hR : 1 ≤ R) (V' : (Fin m → Bool) → Fin n' → E) :
    upAtA κ κ' m R (toAV n' m V') =
      toAV (2 ^ (κ + R)) 0 fun _ x ↦ upAt κ' m hn' hκ V' (K.ofBits x) := by
  subst hκ
  exact upAtA_eq hn' h64 hR V'

end

end

end LeanVM.Protocol.Whir.Sound
