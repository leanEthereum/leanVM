/-
  LeanVM.Guest.B1.Sig.SpToNat

  Big-endian numbers of byte strings (`HashSig.ofBigEndian`): appending, bounds and one byte's digit.
-/

module

public import Common.LeanSphincs.OverPermutation
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith

namespace LeanVM.Guest.B1.Sig

open HashSig (HashInput ofBigEndian)

@[expose] public section

theorem foldl_toNat (b : HashInput) : ∀ init : ℕ,
    b.foldl (fun v byte => 256 * v + byte.toNat) init = init * 256 ^ b.length + ofBigEndian b := by
  induction b with
  | nil => intro; simp [ofBigEndian]
  | cons c b ih =>
    intro init
    simp only [List.foldl_cons, ofBigEndian]
    rw [ih, ih (256 * 0 + c.toNat), List.length_cons, pow_succ]
    ring

theorem toNat_append (a b : HashInput) :
    ofBigEndian (a ++ b) = ofBigEndian a * 256 ^ b.length + ofBigEndian b := by
  simp only [ofBigEndian, List.foldl_append]
  exact foldl_toNat b _

theorem toNat_lt (a : HashInput) : ofBigEndian a < 256 ^ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [ofBigEndian]
  | append_singleton a c ih =>
    have hc : ofBigEndian [c] = c.toNat := by simp [ofBigEndian]
    rw [toNat_append, hc]
    simp only [List.length_append, List.length_singleton, pow_one]
    rw [pow_succ]
    have := c.toNat_lt
    nlinarith

/-- Byte `k` of a big-endian number. -/
theorem toNat_div_mod (d : HashInput) {k : ℕ} (hk : k < d.length) :
    ofBigEndian d / 256 ^ (d.length - 1 - k) % 256 = (d[k]).toNat := by
  have e : d = (d.take k ++ [d[k]]) ++ d.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hl : (d.drop (k + 1)).length = d.length - 1 - k := by simp; omega
  have h1 := toNat_lt (d.drop (k + 1))
  rw [hl] at h1
  have h2 : ofBigEndian d = (ofBigEndian (d.take k) * 256 + d[k].toNat) * 256 ^ (d.length - 1 - k) +
      ofBigEndian (d.drop (k + 1)) := by
    conv_lhs => rw [e]
    rw [toNat_append, toNat_append, hl]
    simp [ofBigEndian]
  rw [h2]
  have hA : 0 < 256 ^ (d.length - 1 - k) := by positivity
  generalize 256 ^ (d.length - 1 - k) = A at h1 hA ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt h1, Nat.zero_add]
  have := d[k].toNat_lt
  omega

end
end LeanVM.Guest.B1.Sig
