module

public import ProverAsm.Model.Gkr.Products.Runs
public import ProverAsm.Bus.X64.Products.Closure.KitCovered
public import ProverAsm.Bus.X64.Products.Defs

/-!
# `round_message_scalar`'s window: the runs' loop in the model

The code walks `runs(lo..hi, identity)` one run at a time from a position `pos` and the runs not yet
passed, `identity.drop j`: `openSum hi f pos ones` is the sum of `f` over the open runs from there
(`runsFrom` with enough fuel, `runsFrom_fuel`). Its steps (`openSum_stop`, `openSum_nil`,
`openSum_in`, `openSum_gap`) are the code's; the window's message is `openSum` from its start past
the runs skipped (`rmsWindow_openSum`).
-/

namespace ProverAsm.Bus.X64.Rms

open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- The sum of `f` over the open runs of `runsFrom hi _ pos ones`, with enough fuel. -/
def openSum (hi : Nat) (f : Nat × Nat → Msg) (pos : Nat) (ones : List (Nat × Nat)) : Msg :=
  ((runsFrom hi (ones.length + (hi - pos) + 1) pos ones).filter fun r ↦ !r.2).foldl
    (fun acc r ↦ add4 acc (f r.1)) 0

end

public section

/-- Sorted runs past `pos`: each ends after it. -/
@[expose] def Past (pos : Nat) (ones : List (Nat × Nat)) : Prop := Sorted ones ∧ ∀ r ∈ ones, pos ≤ r.2

theorem Past.tail {pos : Nat} {r : Nat × Nat} {rs : List (Nat × Nat)} (h : Past pos (r :: rs)) {pos' : Nat}
    (hp : pos' ≤ r.2) : Past pos' rs := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h1
  refine ⟨⟨h4, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩, fun x hx => ?_⟩
  have := h3 x hx; have := h2 x (List.mem_cons_of_mem _ hx); omega

theorem Past.gap {pos : Nat} {ones : List (Nat × Nat)} (h : Past pos ones) {pos' : Nat}
    (hp : ∀ r ∈ ones, pos' ≤ r.2) : Past pos' ones := ⟨h.1, hp⟩

/-- `runsFrom`'s fuel is any bound past the runs and the rows left. -/
theorem runsFrom_fuel (hi : Nat) : ∀ (f1 f2 pos : Nat) (ones : List (Nat × Nat)), Past pos ones →
    ones.length + (hi - pos) < f1 → ones.length + (hi - pos) < f2 →
    runsFrom hi f1 pos ones = runsFrom hi f2 pos ones
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, pos, [], _, _, _ => by simp only [runsFrom]
  | f1 + 1, f2 + 1, pos, r :: rs, hP, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have hr2 := hP.2 r List.mem_cons_self
    conv_lhs => unfold runsFrom
    conv_rhs => unfold runsFrom
    by_cases hp : hi ≤ pos
    · simp only [hp, ite_true]
    · by_cases hr : r.1 ≤ pos
      · simp only [hp, hr, ite_true, ite_false]
        rw [runsFrom_fuel hi f1 f2 _ rs (hP.tail (Nat.min_le_left _ _)) (by omega) (by omega)]
      · simp only [hp, hr, ite_false]
        have hP' : Past (min r.1 hi) (r :: rs) := hP.gap fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · have := hP.1.2 x List.mem_cons_self; omega
          · have := List.rel_of_pairwise_cons hP.1.1 hx; have := hP.1.2 x (List.mem_cons_of_mem _ hx)
            have := hP.1.2 r List.mem_cons_self; omega
        have hm : hi - min r.1 hi < hi - pos := by omega
        rw [runsFrom_fuel hi f1 f2 _ (r :: rs) hP' (by simp; omega) (by simp; omega)]

theorem foldl_add4_init {α : Type} (f : α → Msg) (l : List α) (a : Msg) :
    l.foldl (fun acc x ↦ add4 acc (f x)) a = add4 a (l.foldl (fun acc x ↦ add4 acc (f x)) 0) := by
  rw [foldl_add4, foldl_add4, add4_eq, zero_add]

variable {hi : Nat} {f : Nat × Nat → Msg} {pos : Nat}

/-- Past the end, nothing. -/
theorem openSum_stop {ones : List (Nat × Nat)} (h : hi ≤ pos) : openSum hi f pos ones = 0 := by
  unfold openSum
  generalize ones.length + (hi - pos) = n
  simp [runsFrom, h]

/-- No run left: one open run to the end. -/
theorem openSum_nil (h : pos < hi) : openSum hi f pos [] = f (pos, hi) := by
  unfold openSum
  generalize ([] : List (Nat × Nat)).length + (hi - pos) = n
  simp only [runsFrom, show ¬hi ≤ pos by omega, ite_false, List.filter_cons, Bool.not_false,
    ite_true, List.filter_nil, List.foldl_cons, List.foldl_nil]
  rw [add4_eq, zero_add]

/-- The next run holds `pos`: covered to its end. -/
theorem openSum_in {r : Nat × Nat} {rs : List (Nat × Nat)} (hP : Past pos (r :: rs)) (h : pos < hi) (hr : r.1 ≤ pos) :
    openSum hi f pos (r :: rs) = openSum hi f (min r.2 hi) rs := by
  unfold openSum
  have e : runsFrom hi ((r :: rs).length + (hi - pos) + 1) pos (r :: rs) =
      ((pos, min r.2 hi), true) :: runsFrom hi (rs.length + (hi - min r.2 hi) + 1) (min r.2 hi) rs := by
    have hr2 := hP.2 r List.mem_cons_self
    rw [show (r :: rs).length + (hi - pos) + 1 = (rs.length + (hi - pos) + 1) + 1 by simp; omega]
    generalize hn : rs.length + (hi - min r.2 hi) + 1 = n
    conv_lhs => unfold runsFrom
    simp only [show ¬hi ≤ pos by omega, hr, ite_true, ite_false]
    rw [runsFrom_fuel hi _ n _ rs (hP.tail (Nat.min_le_left _ _)) (by omega) (by omega)]
  rw [e]
  simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false]

/-- The next run starts after `pos`: open to its start, then the runs from there. -/
theorem openSum_gap {r : Nat × Nat} {rs : List (Nat × Nat)} (hP : Past pos (r :: rs)) (h : pos < hi)
    (hr : pos < r.1) :
    openSum hi f pos (r :: rs) = add4 (f (pos, min r.1 hi)) (openSum hi f (min r.1 hi) (r :: rs)) := by
  unfold openSum
  have e : runsFrom hi ((r :: rs).length + (hi - pos) + 1) pos (r :: rs) =
      ((pos, min r.1 hi), false) :: runsFrom hi ((r :: rs).length + (hi - min r.1 hi) + 1) (min r.1 hi) (r :: rs) := by
    generalize hn : (r :: rs).length + (hi - min r.1 hi) + 1 = n
    rw [show (r :: rs).length + (hi - pos) + 1 = ((r :: rs).length + (hi - pos)) + 1 from rfl]
    conv_lhs => unfold runsFrom
    simp only [show ¬hi ≤ pos by omega, show ¬r.1 ≤ pos by omega, ite_false]
    have hm : hi - min r.1 hi < hi - pos := by omega
    have hP' : Past (min r.1 hi) (r :: rs) := hP.gap fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · have := hP.1.2 x List.mem_cons_self; omega
      · have := List.rel_of_pairwise_cons hP.1.1 hx; have := hP.1.2 x (List.mem_cons_of_mem _ hx)
        have := hP.1.2 r List.mem_cons_self; omega
    rw [runsFrom_fuel hi _ n _ (r :: rs) hP' (by simp at hn ⊢; omega) (by simp at hn ⊢; omega)]
  rw [e]
  simp only [List.filter_cons, Bool.not_false, ite_true, List.foldl_cons]
  rw [foldl_add4_init, add4_eq, add4_eq, add4_eq, zero_add]

/-- The runs that end at or before `s` are a prefix: dropping them is dropping `pp`'s count of the
runs' ends. -/
theorem dropWhile_eq_drop (l : List (Nat × Nat)) (s : Nat) :
    l.dropWhile (fun r ↦ decide (r.2 ≤ s)) = l.drop (l.takeWhile fun r ↦ decide (r.2 ≤ s)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x.2 ≤ s
    · simp [hx, ih]
    · simp [hx]

/-- **The window's message** is `openSum` from its start past the runs skipped. -/
theorem rmsWindow_openSum (R fullPairs : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (index : Nat) :
    rmsWindow R fullPairs identity eq values index =
      openSum (min (index * R + R) fullPairs) (fun run ↦ eq.sum run fun pair w ↦ quarticSummand
        (LayerState.lines values pair fun c ↦ values.getD (8 * pair + 4 + c) 0) w) (index * R)
        (identity.drop (identity.takeWhile fun r ↦ decide (r.2 ≤ index * R)).length) := by
  unfold rmsWindow sumOpenRuns runs openSum
  simp only
  rw [dropWhile_eq_drop]

end

end ProverAsm.Bus.X64.Rms
