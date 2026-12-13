/-
  Guest.Functions.Opening.QueriesComplete1

  The completeness of a deeper position's row: its padding run and its fold, at the honest
  values.
-/

module

public import Guest.Functions.Opening.QueriesHonest
public import Guest.Functions.Opening.WalkMatch
public import Guest.Functions.Opening.Interface
import Guest.Functions.Opening.QueriesRow
import Mathlib.Data.List.GetD

/-!
# A deeper row, completeness

With the valuation `σ` the honest values `d.val` on the row's range (`d.Hv σ`):

* `oqPad_complete`, `oqPad_block`: the padding run, when emitted;
* `oqFold_block`: the fold, the rounds in memory at `coefs` (`RoundsAt`), the point `x`, its
  loads where `Q` says.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

namespace QD

variable (d : QD) {rd : Reader} {σ : Val}

/-! ## The places -/

theorem b_le_ch : d.b ≤ d.ch := by rw [ch_off]; omega

theorem ch_le_fo : d.ch ≤ d.fo := by rw [fo_eq]; omega

theorem b_le_fo : d.b ≤ d.fo := le_trans d.b_le_ch d.ch_le_fo

theorem fo_le_v : d.fo ≤ d.v := by
  simp only [v, oqVal, oqAcc, oqRO, d.oqRK_eq]
  omega

theorem ch_le_v : d.ch ≤ d.v := le_trans d.ch_le_fo d.fo_le_v

theorem v_lt_e : d.v < d.e := Nat.lt_succ_self _

/-- The query's index `i` before the fold's value. -/
theorem hv_of {σ : Val} (hv : d.Hv σ) {i : ℕ} (h1 : d.b ≤ i) (h2 : i ≤ d.v) : σ (.n i) = d.val i :=
  hv i h1 (by have := d.v_lt_e; omega)

/-! ## The padding run -/

theorem oqPad_complete (he : d.emit = true) (hv : d.Hv σ) :
    ∀ a, Stmt.atom a ∈ oqPadT (oqK1 d.s d.b) → a.Holds rd σ := by
  have hk1 := d.k1_eq
  have hkL := d.kL_eq
  have hc := d.ch_eq
  have hcv := d.ch_le_v
  have hpl : d.padVals.length = 5 := by rw [padVals_length, he]; rfl
  have v : ∀ i < 5, σ (.n (d.k1 + i)) =
      [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0].getD i 0 := fun i hi => by
    rw [d.hv_of hv (by omega) (by omega), val_pad d he hi]
  intro a ha
  simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · show σ (.n d.k1) = _
    simpa using v 0 (by omega)
  · show σ (.n (d.k1 + 1)) = _
    simpa using v 1 (by omega)
  · show σ (.n (d.k1 + 2)) = _
    simpa using v 2 (by omega)
  · show σ (.n (d.k1 + 3)) = _
    simpa using v 3 (by omega)
  · show σ (.n (d.k1 + 4)) = _
    simpa using v 4 (by omega)

theorem oqPad_block {Q : E → ℕ → Prop} (he : d.emit = true) (hv : d.Hv σ) :
    BlockOkQ rd σ Q (oqPadT (oqK1 d.s d.b)) :=
  blockOkQ_of_quiet rfl (d.oqPad_complete he hv)

/-! ## The fold -/

theorem roundVals_head (j : ℕ) {o : ℕ} (ho : o < 4) :
    (d.roundVals j).getD o 0 = [(d.rd j).alpha, (d.rd j).beta, (d.rd j).beta * d.x, d.t j].getD o 0 := by
  rw [roundVals, List.getD_append _ _ _ _ (by simpa using ho)]

theorem roundVals_out (j : ℕ) {m c : ℕ} (hm : m < 2 ^ (d.s.folds - 1 - j)) (hc : c < 2) :
    (d.roundVals j).getD (4 + (2 * m + c)) 0 = [d.t j * d.loV j m, d.acc j m].getD c 0 := by
  have hl : ([(d.rd j).alpha, (d.rd j).beta, (d.rd j).beta * d.x, d.t j] : List E).length = 4 := rfl
  rw [roundVals, List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
  exact getD_flatMap_const _ (c := 2) (fun _ ↦ rfl) 0 hm hc

/-- **The fold's atoms hold** at the honest values, the rounds at `coefs`, the point `x`, the
challenges where `Q` says. -/
theorem oqFold_block {Q : E → ℕ → Prop} {coefs x : V} (hf1 : 1 ≤ d.s.folds) (hv : d.Hv σ)
    (hR : RoundsAt rd (σ coefs) d.rounds) (hrl : d.rounds.length = d.s.folds) (hx : σ x = d.x)
    (hQ : ∀ l < 2 * d.s.folds, Q (σ coefs) l) :
    BlockOkQ rd σ Q (oqFoldT d.s coefs x d.b d.fo) := by
  refine blockOkQ_of_atoms (oqFoldT_atoms _ _ _ _ _) ?_
  have hbc := d.b_le_fo
  have hvv := d.v_eq hf1
  have hrk := d.oqRK_eq d.fo
  -- a round's value at offset `o`
  have hvr : ∀ j < d.s.folds, ∀ o < (d.roundVals j).length,
      σ (.n (oqRK d.s d.fo j + o)) = (d.roundVals j).getD o 0 := by
    intro j hj o ho
    have h1 : offOf d.roundVals (j + 1) ≤ offOf d.roundVals d.s.folds := offOf_mono _ hj
    simp only [offOf] at h1
    rw [d.hv_of hv (by rw [hrk]; omega) (by rw [hrk]; omega), val_round d hj ho]
  have hlen : ∀ j, 4 + 2 * 2 ^ (d.s.folds - 1 - j) = (d.roundVals j).length := fun j ↦ by
    rw [roundVals_length]
  have hhead : ∀ j < d.s.folds, ∀ o < 4,
      σ (.n (oqRK d.s d.fo j + o)) =
        [(d.rd j).alpha, (d.rd j).beta, (d.rd j).beta * d.x, d.t j].getD o 0 := fun j hj o ho ↦ by
    rw [hvr j hj o (by rw [← hlen]; omega), roundVals_head d j ho]
  have hout : ∀ j < d.s.folds, ∀ m < 2 ^ (d.s.folds - 1 - j), ∀ c < 2,
      σ (.n (oqRO d.s d.fo j + 2 * m + c)) = [d.t j * d.loV j m, d.acc j m].getD c 0 := by
    intro j hj m hm c hc
    rw [show oqRO d.s d.fo j + 2 * m + c = oqRK d.s d.fo j + (4 + (2 * m + c)) by
      simp only [oqRO]; omega, hvr j hj _ (by rw [← hlen]; omega), roundVals_out d j hm hc]
  -- the lanes round `j` reads
  have hlohi : ∀ j < d.s.folds, ∀ m < 2 ^ (d.s.folds - 1 - j),
      σ (.n (oqLoHi d.s d.b d.fo j m).2) + d.t j * σ (.n (oqLoHi d.s d.b d.fo j m).1) = d.acc j m ∧
        σ (.n (oqLoHi d.s d.b d.fo j m).1) = d.loV j m := by
    intro j hj m hm
    have hI : d.s.I = 2 ^ d.s.folds := rfl
    rcases j with _ | j
    · have h2 : 2 * m + 1 < d.s.I := by
        rw [hI]
        have : 2 ^ d.s.folds = 2 * 2 ^ (d.s.folds - 1) := by
          rw [← pow_succ']; congr 1; omega
        simp only [Nat.sub_zero] at hm; omega
      have hrow : ∀ i < d.s.I, σ (.n (d.b + i)) = d.cell i := fun i hi ↦ by
        rw [d.hv_of hv (by omega) (by have := d.ch_off; have := d.ch_le_v; rw [rowVals_length] at *; omega),
          val_row d hi]
      simp only [oqLoHi, ↓reduceIte, loV, acc, lane0]
      rw [hrow _ (by omega), Nat.add_assoc, hrow _ (by omega)]
      exact ⟨rfl, rfl⟩
    · have hm2 : 2 * m + 1 < 2 ^ (d.s.folds - 1 - j) := by
        have : 2 ^ (d.s.folds - 1 - j) = 2 * 2 ^ (d.s.folds - 1 - (j + 1)) := by
          rw [← pow_succ']; congr 1; omega
        omega
      simp only [oqLoHi, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oqAcc, loV, acc]
      have e0 := hout j (by omega) (2 * m) (by omega) 1 (by omega)
      have e1 := hout j (by omega) (2 * m + 1) hm2 1 (by omega)
      simp only [List.getD_cons_succ, List.getD_cons_zero] at e0 e1
      rw [e0, e1]
      exact ⟨rfl, rfl⟩
  intro a ha
  simp only [oqFoldT, List.mem_flatten, List.mem_map, List.mem_range] at ha
  obtain ⟨_, ⟨j, hj, rfl⟩, ha⟩ := ha
  have hRj := hR j (by rw [hrl]; exact hj)
  have g0 := hhead j hj 0 (by omega); have g1 := hhead j hj 1 (by omega)
  have g2 := hhead j hj 2 (by omega); have g3 := hhead j hj 3 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at g0 g1 g2 g3
  unfold oqRoundT at ha
  dsimp only at ha
  rcases List.mem_append.mp ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine atomOkQ_load ?_ (hQ _ (by omega))
      rw [g0]; exact hRj.1
    · refine atomOkQ_load ?_ (hQ _ (by omega))
      rw [g1]; exact hRj.2
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ * σ _
      rw [g2, g1, hx]
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ + σ _
      rw [g3, g0, g2]; rfl
  · simp only [List.mem_flatten, List.mem_map, List.mem_range] at ha
    obtain ⟨_, ⟨m, hm, rfl⟩, ha⟩ := ha
    have o0 := hout j hj m hm 0 (by omega)
    have o1 := hout j hj m hm 1 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at o0 o1
    obtain ⟨hl1, hl2⟩ := hlohi j hj m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ * σ _
      rw [o0, g3, hl2]
    · refine atomOkQ_of_quiet ?_ rfl
      show σ _ = σ _ + σ _
      rw [o1, o0, ← hl1, hl2]

end QD

end
end LeanVM.Guest.Functions
