module

public import ProverAsm.Model.Witness.Columns.BuildWindows
import Mathlib.Tactic.IntervalCases

/-!
# Each table's windows are empty or of the table's height

`build`'s windows after `split_stack`, the `KECCAK` words' buffers and `q_keccak`'s spare slots (`HWins`): a
column `i` of table `t` has the empty window or one of `2^{taus[t]}` slots, when each placed column of table `t` has
`taus[t]` variables (`splitStack_hwins`). `split_stack` gives a placed column `2^variables` slots and an unplaced one
none; the words' buffers and the spare slots, `KECCAK`'s columns, get its steps `2^{taus[KECCAK]}`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- **Each table column's window is empty or of its table's height** `2^{taus[t]}`. -/
def HWins (taus : List Nat) (W : Array Win) : Prop :=
  ∀ t < 6, ∀ i < tableWidths.getD t 0,
    (W.getD (globalColumnBases.getD t 0 + i) Win.empty).len = 0 ∨
      (W.getD (globalColumnBases.getD t 0 + i) Win.empty).len = 2 ^ taus.getD t 0

theorem HWins.replicate (taus : List Nat) (n : Nat) : HWins taus (Array.replicate n Win.empty) := by
  intro t _ i _
  left
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- `set!` at `x` keeps `HWins` when the window is empty or of the height of `x`'s table. -/
theorem HWins.set {taus : List Nat} {W : Array Win} (h : HWins taus W) {x : Nat} {w : Win}
    (hx : ∀ t < 6, ∀ i < tableWidths.getD t 0, x = globalColumnBases.getD t 0 + i →
      w.len = 0 ∨ w.len = 2 ^ taus.getD t 0) : HWins taus (W.set! x w) := by
  intro t ht i hi
  have h0 := h t ht i hi
  rw [Array.getD_eq_getD_getElem?] at h0 ⊢
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hc : x = globalColumnBases.getD t 0 + i
  · rw [ite_eq_left hc]
    by_cases hlt : x < W.size
    · rw [ite_eq_left hlt, Option.getD_some]
      exact hx t ht i hi hc
    · rw [ite_eq_right hlt]
      exact .inl rfl
  · rw [ite_eq_right hc]
    exact h0

/-- A column from `KECCAK`'s base on is one of `KECCAK`'s, if any table's. -/
theorem hwins_keccakCol {x t i : Nat} (hx : globalColumnBases.getD opKeccak 0 ≤ x) (ht : t < 6)
    (hi : i < tableWidths.getD t 0) (he : x = globalColumnBases.getD t 0 + i) : t = opKeccak := by
  rw [globalColumnBases_eq] at hx he
  rw [tableWidths_eq] at hi
  have h5 : opKeccak = 5 := rfl
  rw [h5] at hx ⊢
  interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at hx he hi ⊢ <;> omega

/-- `set!` from `KECCAK`'s base on, of `KECCAK`'s steps, keeps `HWins`. -/
theorem HWins.setK {taus : List Nat} {W : Array Win} (h : HWins taus W) {x : Nat} {w : Win}
    (hx : globalColumnBases.getD opKeccak 0 ≤ x) (hw : w.len = 2 ^ taus.getD opKeccak 0) :
    HWins taus (W.set! x w) :=
  h.set fun t ht i hi he => by rw [hwins_keccakCol hx ht hi he]; exact .inr hw

/-- `carve` keeps `HWins` when each placement it takes is over its table's height. -/
theorem HWins.carve {taus : List Nat} (qLen : Nat) :
    ∀ (L : List (Nat × Placement)) (W : Array Win) (placed : Nat) {W' : Array Win} {placed' : Nat},
      (∀ cp ∈ L, ∀ t < 6, ∀ i < tableWidths.getD t 0, cp.1 = globalColumnBases.getD t 0 + i →
        cp.2.variableCount = taus.getD t 0) →
      HWins taus W → Columns.carve qLen L W placed = some (W', placed') → HWins taus W'
  | [], W, placed, W', placed', _, h, hc => by
    simp only [Columns.carve, Option.some.injEq, Prod.mk.injEq] at hc
    exact hc.1 ▸ h
  | (c, p) :: rest, W, placed, W', placed', hL, h, hc => by
    simp only [Columns.carve] at hc
    split at hc
    · refine HWins.carve qLen rest _ _ (fun cp hcp => hL cp (List.mem_cons_of_mem _ hcp)) ?_ hc
      exact h.set fun t ht i hi he => .inr (by rw [hL (c, p) List.mem_cons_self t ht i hi he])
    · cases hc

/-- A column `split_stack` places is placed at its placement. -/
theorem placedOrder_getD_of_mem {pl : List (Option Placement)} {cp : Nat × Placement} (h : cp ∈ placedOrder pl) :
    pl.getD cp.1 none = some cp.2 := by
  unfold placedOrder at h
  rw [List.mem_mergeSort, List.mem_filterMap] at h
  obtain ⟨⟨p?, i⟩, hm, he⟩ := h
  cases p? with
  | none => cases he
  | some p =>
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp [List.getD_eq_getElem?_getD, hm]

/-- **`build`'s windows** after `split_stack`, the `KECCAK` words' buffers and `q_keccak`'s spare slots, at steps
`2^{taus[KECCAK]}`: each table column's window empty or of its table's height, when each placed column of table
`t` has `taus[t]` variables. -/
theorem splitStack_hwins {pl : List (Option Placement)} {taus : List Nat}
    (hv : ∀ t < 6, ∀ i < tableWidths.getD t 0, ∀ p, pl.getD (globalColumnBases.getD t 0 + i) none = some p →
      p.variableCount = taus.getD t 0)
    {b0 b : Bufs} {wins : Array Win} (hs : splitStack b0 pl = some (b, wins)) {steps : Nat}
    (hst : steps = 2 ^ taus.getD opKeccak 0) :
    HWins taus (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps) := by
  have h1 : HWins taus wins := by
    unfold splitStack at hs
    split at hs
    · rename_i wins' placed hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.2]
      exact HWins.carve _ _ _ _ (fun cp hcp t ht i hi he => hv t ht i hi cp.2 (he ▸ placedOrder_getD_of_mem hcp))
        (HWins.replicate _ _) hc
    · cases hs
  have h2 : HWins taus (virtualWindows wins steps) := by
    unfold virtualWindows
    refine fold_inv (fun _ W => HWins taus W) _ _ _
      (fold_inv (fun _ W => HWins taus W) _ _ _ h1 fun w _ W hW =>
        hW.setK (Nat.le_add_right_of_le (Nat.le_add_right _ _)) hst)
      fun v _ W hW => hW.setK (Nat.le_add_right_of_le (Nat.le_add_right _ _)) hst
  have h3 := h2.set (x := qkeccak) (w := Win.empty) fun _ _ _ _ _ => .inl rfl
  unfold spareWindows
  exact fold_inv (fun _ W => HWins taus W) _ _ _ h3 fun k _ W hW => hW.setK (Nat.le_add_right _ _) hst

end ProverAsm.Model.Witness.Columns

end
