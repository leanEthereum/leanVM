/-
  LeanVM.Guest.B1.Sig.SpIndex

  The hypertree index the check's windows spell: the dispatches' arms, the index's pieces they pin,
  and a node row's address lane.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpAddr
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

A node row's address lane `4` reads a window cell under a shift with the immediate
`x^(8 - s) (z x^32 + y)` (`lane4_node`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Words -/

theorem word_add_word (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [word, word, word, K.ofBits_xor, K.ofBits_xor]; rfl

theorem word_mul_two_pow {a s : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word a 0 * word (2 ^ s) 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, mul_comm, Value.ofBits_two_pow_mul h]
  rfl

theorem word_add_low {a b s : ℕ} (hb : b < 2 ^ s) :
    word (2 ^ s * a) 0 + word b 0 = word (2 ^ s * a + b) 0 := by
  rw [word_add_word, Value.two_pow_mul_xor hb, Nat.xor_self]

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

/-- A lower layer's arm: its window, its leaf's pin, its accumulator. -/
theorem spLowArm_eqs {l b : ℕ} (h : Cmd.SatList rd ρ (spLowArm l b)) :
    Cmd.SatList rd ρ (spWindow l (spLowCell l) 0 5 false (b % 32)) ∧ ρ (.hx l) = word (b % 32) 0 ∧
      ρ (.acc 1 (32 + l)) = (spAccTerm 1 (32 + l) (b * 2 ^ (8 * (7 - l)))).eval ρ := by
  simp only [spLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A top window's arm: its window, the index piece it spells, its accumulator. -/
theorem spTopArm_eqs {w b : ℕ} (h : Cmd.SatList rd ρ (spTopArm w b)) :
    Cmd.SatList rd ρ (spWindow 2 (spTopCell w) (spTopLo w) (spTopN w) (w == 2) (b % 2 ^ spTopN w)) ∧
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

/-! ## A node row's address -/

/-- **Lane `4` of a node row** under the shift `s`: the window cell's high limb `x^8 w` and the
immediate `x^(8 - s) (z x^32 + y)`, `y` below `2^s`, give the word `2^32 z + 2^s w + y`. -/
theorem lane4_node {f : KeccakFlags} {s : Fin 8} (hsh : f.shift = some s) {cells : Fin 13 → E}
    {imm : K} {w y z : ℕ} (hc : (cells 2).limb 1 = K.ofBits (2 ^ 8 * w))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * (2 ^ 32 * z + y))) (hy : y < 2 ^ s.val)
    (hwy : 2 ^ s.val * w + y < 2 ^ 32) (hz : z < 2 ^ 24) :
    lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ 32 * z + (2 ^ s.val * w + y))) := by
  have hsv := s.isLt
  have hb : 8 - s.val < 64 := by omega
  have hA : 2 ^ 32 * z + (2 ^ s.val * w + y) < 2 ^ 56 := by omega
  have hP : ∀ A, A < 2 ^ 56 → 2 ^ (8 - s.val) * A < 2 ^ 64 := fun A hA' =>
    calc 2 ^ (8 - s.val) * A < 2 ^ 8 * 2 ^ 56 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hA' (by positivity)
      _ = 2 ^ 64 := by norm_num
  have e8 : 2 ^ 8 * w = 2 ^ (8 - s.val) * (2 ^ s.val * w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hx : 2 ^ s.val * w ^^^ (2 ^ 32 * z + y) = 2 ^ 32 * z + (2 ^ s.val * w + y) := by
    have e1 : 2 ^ 32 * z + y = 2 ^ 32 * z ^^^ y := (Value.two_pow_mul_xor (by omega)).symm
    have e2 : 2 ^ 32 * z ^^^ (2 ^ s.val * w + y) = 2 ^ 32 * z + (2 ^ s.val * w + y) :=
      Value.two_pow_mul_xor hwy
    have e3 : 2 ^ s.val * w ^^^ y = 2 ^ s.val * w + y := Value.two_pow_mul_xor hy
    rw [e1, ← Nat.xor_assoc, Nat.xor_comm (2 ^ s.val * w), Nat.xor_assoc, e3, e2]
  have e : (K.ofBits (2 ^ 8 * w) + imm) * K.inv (g ^ (8 - s.val)) =
      K.ofBits (2 ^ 32 * z + (2 ^ s.val * w + y)) := by
    rw [himm, e8, ← Value.ofBits_two_pow_mul (hP _ (by omega)), ← Value.ofBits_two_pow_mul (hP _ (by omega)),
      ← mul_add, ← K.ofBits_xor, hx, ← Value.g_pow_eq_ofBits hb,
      show K.inv (g ^ (8 - s.val)) = (g ^ (8 - s.val))⁻¹ from rfl, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ g_ne_zero), one_mul]
  simp only [lane4, hsh, hc, e]
  rfl

end
end LeanVM.Guest.B1.Sig
