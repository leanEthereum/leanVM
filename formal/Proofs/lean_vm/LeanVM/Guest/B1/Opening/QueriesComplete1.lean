/-
  LeanVM.Guest.B1.Opening.QueriesComplete1

  The completeness of a deeper position's row: its padding run, its lanes and its dot product
  with the eq table, at the honest values.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesHonest
public import LeanVM.Guest.B1.Opening.WalkMatch
public import LeanVM.Guest.B1.Opening.Interface
import LeanVM.Guest.B1.Opening.QueriesRow
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD

/-!
# A deeper row, completeness

With the valuation `σ` the honest values `d.val` on the row's range (`d.Hv σ`):

* `oqPad_complete`, `oqPad_block`: the padding run, when emitted;
* `oqSplits_block`: the lanes;
* `oqDot_block`: the dot product, the eq table of the level's challenges at `eqw` (`EqwAt`), its
  loads where `Q` says;
* `val_v_fold`: the fold's value is `foldRow` of the row's lanes at the challenges.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace QD

variable (d : QD) {rd : Reader} {σ : Val}

/-! ## The places -/

theorem b_le_ch : d.b ≤ d.ch := by rw [ch_off]; omega

theorem ch_le_D : d.ch ≤ d.D := by unfold D; omega

theorem D_le_v : d.D ≤ d.v := by unfold v dotAcc; omega

theorem ch_le_v : d.ch ≤ d.v := le_trans d.ch_le_D d.D_le_v

theorem v_lt_e : d.v < d.e := Nat.lt_succ_self _

/-- The query's index `i` before the fold's value. -/
theorem hv_of {σ : Val} (hv : d.Hv σ) {i : ℕ} (h1 : d.b ≤ i) (h2 : i ≤ d.v) : σ (.n i) = d.val i :=
  hv i h1 (by have := d.v_lt_e; omega)

/-! ## The padding run -/

theorem oqPad_complete (he : d.emit = true) (hv : d.Hv σ) :
    ∀ a, Stmt.atom a ∈ oqPadT (oqK2 d.s d.b) → a.Holds rd σ := by
  have hk1 := d.k1_eq
  have hk2 := d.k2_eq
  have hkL := d.kL_eq
  have hc := d.ch_eq
  have hcv := d.ch_le_v
  have hpl : d.padVals.length = 5 := by rw [padVals_length, he]; rfl
  have v : ∀ i < 5, σ (.n (d.k2 + i)) =
      [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0].getD i 0 := fun i hi => by
    rw [d.hv_of hv (by omega) (by omega), val_pad d he hi]
  intro a ha
  simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · show σ (.n d.k2) = _
    simpa using v 0 (by omega)
  · show σ (.n (d.k2 + 1)) = _
    simpa using v 1 (by omega)
  · show σ (.n (d.k2 + 2)) = _
    simpa using v 2 (by omega)
  · show σ (.n (d.k2 + 3)) = _
    simpa using v 3 (by omega)
  · show σ (.n (d.k2 + 4)) = _
    simpa using v 4 (by omega)

theorem oqPad_block {Q : E → ℕ → Prop} (he : d.emit = true) (hv : d.Hv σ) :
    BlockOkQ rd σ Q (oqPadT (oqK2 d.s d.b)) :=
  blockOkQ_of_quiet rfl (d.oqPad_complete he hv)

/-! ## The lanes -/

theorem cell_limb0 (j : ℕ) : (d.cell j).limb 0 = d.row.getD (2 * j) 0 := by simp [cell]

theorem cell_limb1 (j : ℕ) : (d.cell j).limb 1 = d.row.getD (2 * j + 1) 0 := by simp [cell]

theorem cell_limb2 (j : ℕ) : (d.cell j).limb 2 = 0 := by simp [cell]

/-- The middle cell's high limb, from its low one (`split_limbs`). -/
theorem cell_split (p : ℕ) : (d.cell (3 * p + 1) + ofK (d.row.getD (6 * p + 2) 0)) * yInvW =
    ofK (d.row.getD (6 * p + 3) 0) := by
  have h := split_hi (d.cell_limb2 (3 * p + 1))
  rw [show yInvW = y⁻¹ by rw [y_inv]; rfl]
  simpa [cell, show 2 * (3 * p + 1) = 6 * p + 2 by omega,
    show 2 * (3 * p + 1) + 1 = 6 * p + 3 by omega] using h

/-- The row's cells, at the honest values. -/
theorem sigma_cell (hv : d.Hv σ) {j : ℕ} (hj : j < d.s.ncells) :
    σ (.n (d.b + j)) = d.cell j := by
  have hc := d.ch_off
  have hcv := d.ch_le_v
  rw [rowVals_length] at hc
  rw [d.hv_of hv (by omega) (by omega), val_row d hj]

/-- **The lanes' atoms hold** at the honest values. -/
theorem oqSplits_complete (hb : d.s.base ≠ 1) (hv : d.Hv σ) :
    ∀ a, Stmt.atom a ∈ oqSplitsT d.s d.b d.ch → a.Holds rd σ := by
  have hn : d.s.ncells = 3 * d.s.I / 2 := by simp [Oq.ncells, hb]
  intro a ha
  simp only [oqSplitsT, List.mem_flatten, List.mem_map, List.mem_range] at ha
  obtain ⟨_, ⟨p, hp, rfl⟩, ha⟩ := ha
  have sv : ∀ r < 10, σ (.n (d.ch + 10 * p + r)) = (d.splitL p).getD r 0 := fun r hr ↦ by
    have := d.D_le_v
    rw [d.hv_of hv (by have := d.ch_off; omega) (by unfold D at this; omega), val_split d hp hr]
  have c0 := d.sigma_cell hv (j := 3 * p) (by omega)
  have c1 := d.sigma_cell hv (j := 3 * p + 1) (by omega)
  have c2 := d.sigma_cell hv (j := 3 * p + 2) (by omega)
  have g : ∀ r (hr : r < 10), σ (.n (d.ch + 10 * p + r)) = (d.splitL p).getD r 0 := sv
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega)
  have g6 := g 6 (by omega); have g7 := g 7 (by omega); have g8 := g 8 (by omega)
  have g9 := g 9 (by omega)
  simp only [splitL, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at g0 g1 g2 g3 g4
  simp only [splitL, List.getD_cons_zero, List.getD_cons_succ] at g5 g6 g7 g8 g9
  unfold oqSplitT at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  simp only [← Nat.add_assoc] at c0 c1 c2
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · show σ _ = σ _ + σ _; rw [g1, c1, g0]
  · show σ _ = _; rw [g2]
  · show σ _ = σ _ * σ _; rw [g3, g1, g2, d.cell_split p]
  · show IsInK _ ∧ IsInK _; rw [g0, g3]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  · show σ _ = _; rw [g4]
  · show σ _ = σ _ * σ _; rw [g5, g4, g0]
  · show σ _ = σ _ + σ _; rw [g6, c0, g5]
  · show σ _ = _; rw [g7]
  · show σ _ = σ _ * σ _; rw [g8, g7, c2]
  · show σ _ = σ _ + σ _; rw [g9, g3, g8]

theorem oqSplitsT_quiet (s : Oq) (b S : ℕ) : quietB (oqSplitsT s b S) = true :=
  quietB_flatten_map fun _ _ ↦ rfl

theorem oqSplits_block {Q : E → ℕ → Prop} (hb : d.s.base ≠ 1) (hv : d.Hv σ) :
    BlockOkQ rd σ Q (oqSplitsT d.s d.b d.ch) :=
  blockOkQ_of_quiet (oqSplitsT_quiet _ _ _) (d.oqSplits_complete hb hv)

/-! ## The dot product -/

/-- **The dot product's atoms hold** at the honest values, the eq table of the challenges at
`eqw`, its loads where `Q` says. -/
theorem oqDot_block {Q : E → ℕ → Prop} {eqw : V} (hf1 : 1 ≤ d.s.folds) (hv : d.Hv σ)
    (hal : d.alphas.length = d.s.folds) (hE : EqwAt rd (σ eqw) d.alphas)
    (hQ : ∀ l < d.s.I, Q (σ eqw) l) :
    BlockOkQ rd σ Q (dotT eqw d.D (oqLane d.ch) d.s.I) := by
  have hI2 : 2 ≤ d.s.I := by
    show 2 ≤ 2 ^ d.s.folds
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d.s.folds := Nat.pow_le_pow_right (by omega) hf1
  have hIa : d.s.I = 2 ^ d.alphas.length := by rw [hal]; rfl
  have hev : d.s.I % 2 = 0 := by
    rw [show d.s.I = 2 ^ d.s.folds from rfl, show d.s.folds = d.s.folds - 1 + 1 by omega, pow_succ]
    omega
  have sd : ∀ o < 3 * d.s.I - 1, σ (.n (d.D + o)) = d.dotV o := fun o ho ↦ by
    rw [d.hv_of hv (by have := d.ch_le_D; have := d.ch_off; omega)
      (by unfold v dotAcc; omega), val_dot d ho]
  have sl : ∀ l < d.s.I, σ (.n (oqLane d.ch l)) = d.lane l := fun l hl ↦ by
    have := d.ch_off
    have hle : oqLane d.ch l < d.D := by
      unfold oqLane D; split <;> omega
    rw [d.hv_of hv (by unfold oqLane; omega) (by have := d.D_le_v; omega), val_lane d hf1 hl]
  have he : ∀ l < d.s.I, LoadHolds rd (σ eqw) l (d.eqE l) := fun l hl ↦ hE l (by rw [← hIa]; exact hl)
  refine blockOkQ_of_atoms (dotT_atoms _ _ _ _) fun a ha ↦ ?_
  simp only [dotT, List.mem_flatten, List.mem_map, List.mem_range] at ha
  obtain ⟨_, ⟨l, hl, rfl⟩, ha⟩ := ha
  unfold dotStepT at ha
  split at ha
  · subst l
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl
    · refine atomOkQ_load ?_ (hQ 0 hl)
      rw [show d.D = d.D + 0 from rfl, sd 0 (by omega)]
      simpa [dotV] using he 0 hl
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ * σ _
      rw [sd 1 (by omega), show d.D = d.D + 0 from rfl, sd 0 (by omega), sl 0 hl]
      simp [dotV, dacc]
  · rename_i hl0
    have e0 := sd (3 * l - 1) (by omega)
    have e1 := sd (3 * l) (by omega)
    have e2 := sd (3 * l + 1) (by omega)
    have ep := sd (3 * l - 2) (by omega)
    rw [show d.D + (3 * l - 1) = d.D + 3 * l - 1 by omega] at e0
    rw [show d.D + (3 * l - 2) = d.D + 3 * l - 2 by omega] at ep
    rw [show d.D + (3 * l + 1) = d.D + 3 * l + 1 by omega] at e2
    have v0 : d.dotV (3 * l - 1) = d.eqE l := by
      simp [dotV, show 3 * l - 1 ≠ 0 by omega, show (3 * l - 1 + 1) % 3 = 0 by omega,
        show (3 * l - 1 + 1) / 3 = l by omega]
    have v1 : d.dotV (3 * l) = d.eqE l * d.lane l := by
      simp [dotV, show 3 * l ≠ 0 by omega, show (3 * l + 1) % 3 = 1 by omega,
        show (3 * l + 1) / 3 = l by omega]
    have v2 : d.dotV (3 * l + 1) = d.dacc l := by
      simp [dotV, show (3 * l + 1 + 1) % 3 = 2 by omega, show (3 * l + 1 + 1) / 3 = l by omega]
    have vp : d.dotV (3 * l - 2) = d.dacc (l - 1) := by
      rcases l with _ | l
      · omega
      rcases l with _ | l
      · simp [dotV]
      · simp [dotV, show 3 * (l + 2) - 2 ≠ 0 by omega, show (3 * (l + 2) - 2 + 1) % 3 = 2 by omega,
          show (3 * (l + 2) - 2 + 1) / 3 = l + 1 by omega]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl
    · refine atomOkQ_load ?_ (hQ l hl)
      rw [e0, v0]; exact he l hl
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ * σ _
      rw [e1, v1, e0, v0, sl l hl]
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ + σ _
      rw [e2, v2, ep, vp, e1, v1]
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rfl

/-- **The fold's value** at the honest values: `foldRow` of the row's lanes at the challenges. -/
theorem val_v_fold {eqw : V} (hb : d.s.base ≠ 1) (hf1 : 1 ≤ d.s.folds) (hv : d.Hv σ)
    (hrow : d.row.length = 2 * d.s.ncells) (hal : d.alphas.length = d.s.folds)
    (hE : EqwAt rd (σ eqw) d.alphas) :
    σ (.n d.v) = foldRow (lanesOf (baseIndex d.s.base) d.alphas.length d.row) d.alphas := by
  have hdot := d.oqDot_block (Q := fun _ _ ↦ True) (eqw := eqw) hf1 hv hal hE (fun _ _ ↦ trivial)
  have h := oqFold_sound (rd := rd) (σ := σ) hb hf1 (b := d.b) (S := d.ch) (D := d.D)
    (d.oqSplits_complete hb hv) (fun a ha ↦ (hdot _ ha).1)
    (fun j hj ↦ by rw [d.sigma_cell hv hj]; exact d.cell_limb2 j) hal hE
  have hr : oqRow d.s d.b σ = d.row := by
    refine List.ext_getElem (by rw [length_oqRow, hrow]) fun i h1 h2 ↦ ?_
    have hl := length_oqRow d.s d.b σ
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
      getD_oqRow _ _ _ (by omega), d.sigma_cell hv (by omega)]
    split
    · rw [d.cell_limb0, show 2 * (i / 2) = i by omega]
    · rw [d.cell_limb1, show 2 * (i / 2) + 1 = i by omega]
  rw [hr] at h
  exact h

end QD

end
end LeanVM.Guest.B1
