/-
  LeanVM.Guest.B1.Sig.SpIndex

  The hypertree index the check's windows spell: the dispatches' arms and the index's pieces they
  pin.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpValues
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases

/-!
# The index

`verify_lean_sphincs` hints the index's pieces `hx` and dispatches on its five windows `wins`
(`spLayers`): the bottom leaf in window `0`'s arm's low five bits, the middle leaf in window `1`'s
arm, the top leaf's bits `0` to `2`, `3` to `10` and `11` to `17` in windows `2`, `3`, `4`'s arms
(`spTopArm`, the last arm's top bit unused). Each arm pins its piece (`spLowArm_eqs`,
`spTopArm_eqs`), so the pieces are the numbers the arms spell (`sp_hx_pins`): `hx[0]`, `hx[1]`,
`hx[2]` the three layers' leaves of the index `spIndexOf`, `hx[3]` and `hx[4]` the top leaf above
its first and second windows.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The windows' arms -/

/-- FORS window `i`'s arm, below `SP_FORS_ARMS`. -/
noncomputable def spFwArm (ρ : SphName → E) (i : ℕ) : ℕ := logG (ρ (.fw i)) spArms

/-- The index windows' arms: a byte, `32`, `8`, then bytes. -/
def spWinArms (j : ℕ) : ℕ := if j = 1 then 32 else if j = 2 then 8 else 256

/-- Index window `j`'s arm. -/
noncomputable def spWinArm (ρ : SphName → E) (j : ℕ) : ℕ := logG (ρ (.win j)) (spWinArms j)

/-! ## A dispatch -/

/-- **A dispatch takes the arm of its word**, below `n ≤ 256`. -/
theorem sp_match_arm {X : Type} {rd : Reader} {ρ : X → E} {x : X} {n : ℕ} (hn : n ≤ 256)
    {f : ℕ → List (Cmd X)} (h : Cmd.Sat rd ρ (.match_ (.v x) ((List.range n).map f))) :
    logG (ρ x) n < n ∧ Cmd.SatList rd ρ (f (logG (ρ x) n)) := by
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : logG (ρ x) n = i := logG_eq hi (by omega) e
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- **The hypertree's dispatches take their windows' arms.** -/
theorem sp_layers_arms (h : Cmd.SatList rd ρ spLayers) :
    (∀ l < 2, spWinArm ρ l < spWinArms l ∧ Cmd.SatList rd ρ (spLowArm l (spWinArm ρ l))) ∧
    ∀ w < 3, spWinArm ρ (w + 2) < spWinArms (w + 2) ∧
      Cmd.SatList rd ρ (spTopArm w (spWinArm ρ (w + 2))) := by
  simp only [spLayers, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨-, h0, -, h1, -⟩, ht⟩ := h
  refine ⟨fun l hl => ?_, fun w hw => ?_⟩
  · interval_cases l
    · exact sp_match_arm (by decide) h0
    · exact sp_match_arm (by decide) h1
  · have e : spTopArms w = spWinArms (w + 2) := by interval_cases w <;> rfl
    have := ht w (Nat.zero_le _) hw
    rw [e] at this
    exact sp_match_arm (by interval_cases w <;> decide) this

/-! ## The arms' equations -/

/-- A lower layer's arm: its path, its leaf's pin, its accumulator. -/
theorem spLowArm_eqs {l b : ℕ} (h : Cmd.SatList rd ρ (spLowArm l b)) :
    Cmd.SatList rd ρ (spLowPath l b) ∧ ρ (.hx l) = word (b % 32) 0 ∧
      ρ (.acc 1 (32 + l)) = (spAccTerm 1 (32 + l) (b * 2 ^ (8 * (7 - l)))).eval ρ := by
  simp only [spLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A top window's arm: its rows and pins, the index piece it spells, its accumulator. -/
theorem spTopArm_eqs {w b : ℕ} (h : Cmd.SatList rd ρ (spTopArm w b)) :
    Cmd.SatList rd ρ (spTopWindow w b) ∧
      ρ (.hx (w + 2)) = (spTopIdx w b).eval ρ ∧
      ρ (.acc 1 (34 + w)) = (spAccTerm 1 (34 + w) (b * 2 ^ spTopAt w)).eval ρ := by
  simp only [spTopArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The index piece a top arm spells: the piece above it at `x^n` plus the arm's low `n` bits. -/
theorem spTopIdx_eval {w b : ℕ} (hw : w < 2) :
    (spTopIdx w b).eval ρ = ρ (.hx (w + 3)) * word (2 ^ spTopN w) 0 + word (b % 2 ^ spTopN w) 0 := by
  unfold spTopIdx
  split
  · omega
  by_cases h0 : b % 2 ^ spTopN w = 0
  · simp only [h0, ↓reduceIte, Tm.eval, word_zero, add_zero]
  · simp only [h0, ↓reduceIte, Tm.eval]

/-! ## The index -/

/-- **The index the windows spell**: the top leaf's bits `11` to `17`, `3` to `10` and `0` to `2`
(windows `4`, `3`, `2`), then the middle leaf (window `1`) and the bottom leaf (window `0`'s low five
bits). -/
noncomputable def spIndexOf (ρ : SphName → E) : ℕ :=
  ((spWinArm ρ 4 % 128 * 2 ^ 8 + spWinArm ρ 3) * 2 ^ 3 + spWinArm ρ 2) * 2 ^ 10 + spWinArm ρ 1 * 2 ^ 5 +
    spWinArm ρ 0 % 32

/-- **The index's pieces are the index's**: the three layers' leaves, the top leaf above its first
and its second window, from the arms' pins. -/
theorem sp_hx_pins (h : Cmd.SatList rd ρ spLayers) :
    ρ (.hx 0) = word (spIndexOf ρ % 32) 0 ∧ ρ (.hx 1) = word (spIndexOf ρ / 32 % 32) 0 ∧
      ρ (.hx 2) = word (spIndexOf ρ / 2 ^ 10) 0 ∧ ρ (.hx 3) = word (spIndexOf ρ / 2 ^ 13) 0 ∧
      ρ (.hx 4) = word (spIndexOf ρ / 2 ^ 21) 0 ∧ spIndexOf ρ < 2 ^ 28 := by
  obtain ⟨hl, ht⟩ := sp_layers_arms h
  have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
  have a2 : spWinArm ρ 2 < 8 := (ht 0 (by omega)).1
  have a3 : spWinArm ρ 3 < 256 := (ht 1 (by omega)).1
  have p0 : ρ (.hx 0) = word (spWinArm ρ 0 % 32) 0 := (spLowArm_eqs (hl 0 (by omega)).2).2.1
  have p1 : ρ (.hx 1) = word (spWinArm ρ 1 % 32) 0 := (spLowArm_eqs (hl 1 (by omega)).2).2.1
  have p2 : ρ (.hx 2) = ρ (.hx 3) * word (2 ^ 3) 0 + word (spWinArm ρ 2 % 2 ^ 3) 0 := by
    have := (spTopArm_eqs (ht 0 (by omega)).2).2.1
    rwa [spTopIdx_eval (by omega)] at this
  have p3 : ρ (.hx 3) = ρ (.hx 4) * word (2 ^ 8) 0 + word (spWinArm ρ 3 % 2 ^ 8) 0 := by
    have := (spTopArm_eqs (ht 1 (by omega)).2).2.1
    rwa [spTopIdx_eval (by omega)] at this
  have q4 : ρ (.hx 4) = word (spWinArm ρ 4 % 128) 0 := (spTopArm_eqs (ht 2 (by omega)).2).2.1
  have q3 : ρ (.hx 3) = word (2 ^ 8 * (spWinArm ρ 4 % 128) + spWinArm ρ 3) 0 := by
    rw [p3, q4, word_mul_two_pow (by omega), Nat.mod_eq_of_lt (show spWinArm ρ 3 < 2 ^ 8 from a3),
      word_add_low (show spWinArm ρ 3 < 2 ^ 8 from a3)]
  have q2 : ρ (.hx 2) = word (2 ^ 3 * (2 ^ 8 * (spWinArm ρ 4 % 128) + spWinArm ρ 3) + spWinArm ρ 2) 0 := by
    rw [p2, q3, word_mul_two_pow (by omega), Nat.mod_eq_of_lt (show spWinArm ρ 2 < 2 ^ 3 from a2),
      word_add_low (show spWinArm ρ 2 < 2 ^ 3 from a2)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p0]; congr 1; unfold spIndexOf; omega
  · rw [p1]; congr 1; unfold spIndexOf; omega
  · rw [q2]; congr 1; unfold spIndexOf; omega
  · rw [q3]; congr 1; unfold spIndexOf; omega
  · rw [q4]; congr 1; unfold spIndexOf; omega
  · unfold spIndexOf; omega

end
end LeanVM.Guest.B1.Sig
