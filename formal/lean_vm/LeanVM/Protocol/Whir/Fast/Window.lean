/-
  LeanVM.Protocol.Whir.Fast.Window

  Decoding a round's tuple by any interpolator on the first columns of the agreement set.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentC
import LeanVM.ToMathlib.Array

/-!
# Decoding on the window

A round's tuple of degree at most `d` agreeing with the word on the agreement set `cols` (more
than `d` columns) is interpolated on the window, the first `d + 1` columns of `cols`, by any
interpolator (`Interp`), and kept if it agrees with the word on all of `cols` (`windowDec`). The
interpolant on `d + 1` distinct columns is unique, so `windowDec` is decoding by interpolation
whatever the interpolator (`windowDec_eq_interpDecC`).
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Sound.Newton
  Polynomial

@[expose] public section

/-- The word's `2^(m+1)` lanes as a tuple. -/
def qOf (n m : ℕ) (QA : AV) : (Fin (m + 1) → Bool) → Fin n → E :=
  rowsOf (m + 1) fun j (x : Fin n) ↦ (QA.getD x #[]).getD j 0

/-- `V` holds the values of a tuple of degree at most `d` agreeing with the word on `T`. -/
def Interp {n : ℕ} (dom : Fin n ↪ E) (d m : ℕ) (QA : AV) (T : List (Fin n)) (V : AV) : Prop :=
  ∃ P : (Fin (m + 1) → Bool) → E[X], DegLE d P ∧
    (∀ v, ∀ x ∈ T, (P v).eval (dom x) = qOf n m QA v x) ∧ V = toAV n (m + 1) (valsT dom P)

/-- **Decoding on the window** with the interpolator `interp`. -/
def windowDec {n : ℕ} (interp : List (Fin n) → AV) (d m : ℕ) (QA : AV) (cols : List (Fin n)) :
    Option AV :=
  if d + 1 ≤ cols.length then
    let V := interp (cols.take (d + 1))
    if agreeAll m QA cols V then some V else none
  else none

/-- **The Newton interpolants' values are any interpolator's** on the window. -/
theorem valsOf_eq_of_interp {κ R : ℕ} (h : κ + R ≤ 64) {d m : ℕ} {QA : AV}
    {cols : List (Fin (2 ^ (κ + R)))} (hnd : (cols.take (d + 1)).Nodup)
    (hlen : (cols.take (d + 1)).length = d + 1) {V : AV}
    (hI : Interp (domain κ R h) d m QA (cols.take (d + 1)) V) :
    valsOf (2 ^ (κ + R)) m (interpFs d m QA cols) = V := by
  classical
  obtain ⟨P, hP, hag, rfl⟩ := hI
  unfold valsOf toAV interpFs
  refine congrArg Array.ofFn (funext fun x ↦ congrArg Array.ofFn (funext fun k ↦ ?_))
  set v := (bitsEquiv (m + 1)).symm k
  set pts := winPtsC d QA cols k
  have hpts : liftPts pts = (cols.take (d + 1)).map fun t ↦ (domain κ R h t, qOf _ m QA v t) := by
    unfold pts winPtsC liftPts
    rw [List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, qOf, rowsOf, v, bitsToNat_symm]
    rfl
  have hnodes : ((liftPts pts).map (·.1)).Nodup := by
    rw [hpts, List.map_map]
    exact hnd.map (domain κ R h).injective
  have hlenF : (nForm (liftPts pts)).2.length = d + 1 := by
    rw [(nForm_fst _).2, hpts, List.length_map, hlen]
  rw [Array.getD_ofFn _ k.isLt, nEvalK_eq]
  change nEval ((nFormK pts).1.map ofK) (nFormK pts).2 (ofK (K.ofBits x)) =
    (P v).eval (domain κ R h x)
  have hF := nFormK_eq pts
  rw [show (nFormK pts).1.map ofK = (nForm (liftPts pts)).1 by rw [hF],
    show (nFormK pts).2 = (nForm (liftPts pts)).2 by rw [hF], ← nEval_eq _ _ _
    (by rw [(nForm_fst _).1, (nForm_fst _).2, List.length_map]; omega)]
  change _ = (P v).eval (ofK (K.ofBits x))
  congr 1
  refine eq_of_degree_sub_lt_of_eval_finset_eq ((cols.take (d + 1)).map (domain κ R h)).toFinset
    ?_ fun z hz ↦ ?_
  · rw [List.toFinset_card_of_nodup (hnd.map (domain κ R h).injective), List.length_map, hlen]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have := natDegree_nP (nForm (liftPts pts)).1 (nForm (liftPts pts)).2
      rw [hlenF] at this
      exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast Nat.lt_succ_of_le le_rfl)
    · exact (degree_le_of_natDegree_le (hP v)).trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [nForm_eval (liftPts pts) hnodes (domain κ R h t, qOf _ m QA v t)
      (by rw [hpts]; exact List.mem_map_of_mem ht), hag v t ht]

/-- **Decoding on the window is decoding by interpolation**, for any interpolator, on increasing
columns. -/
theorem windowDec_eq_interpDecC {κ R : ℕ} (h : κ + R ≤ 64)
    (interp : List (Fin (2 ^ (κ + R))) → AV) (d m : ℕ) (QA : AV)
    {cols : List (Fin (2 ^ (κ + R)))} (hcols : cols.Pairwise (· < ·))
    (hI : ∀ T : List (Fin (2 ^ (κ + R))), T.Nodup → T.length = d + 1 →
      Interp (domain κ R h) d m QA T (interp T)) :
    windowDec interp d m QA cols = interpDecC (2 ^ (κ + R)) d m QA cols := by
  unfold windowDec interpDecC
  by_cases hl : d + 1 ≤ cols.length
  · have hnd : (cols.take (d + 1)).Nodup :=
      (hcols.imp fun h ↦ ne_of_lt h).nodup.sublist (List.take_sublist _ _)
    have hlen : (cols.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
    rw [ite_eq_left hl, ite_eq_left hl]
    dsimp only
    rw [valsOf_eq_of_interp h hnd hlen (hI _ hnd hlen)]
  · rw [ite_eq_right hl, ite_eq_right hl]

end

end LeanVM.Protocol.Whir.Fast
