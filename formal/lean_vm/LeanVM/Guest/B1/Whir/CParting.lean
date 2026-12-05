/-
  LeanVM.Guest.B1.Whir.CParting

  Where two positions of a Merkle tree part: the highest bit they differ in.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Positivity
public import Batteries.Data.Nat.Bitwise.Lemmas

/-!
# Where two positions part

Two leaf positions `a < b` part at bit `t = log2 (b xor a)`: the level below which their paths are
two and above which they are one.

* `xor_parting`: the bits above `t` are the same, and bit `t` is `0` in `a` and `1` in `b`;
* `parting_cap`: parting at or above `pd`, they are in different subtrees of height `pd`, in order.
-/

namespace LeanVM.Guest.B1.Whir

public section

/-- **Two positions `a < b` part at bit `t = log2 (b xor a)`**: the bits above it are the same, and
it is `0` in `a` and `1` in `b`. -/
theorem xor_parting {a b : ℕ} (h : a < b) :
    a / 2 ^ (Nat.log2 (b ^^^ a) + 1) = b / 2 ^ (Nat.log2 (b ^^^ a) + 1) ∧
      a / 2 ^ Nat.log2 (b ^^^ a) % 2 = 0 ∧ b / 2 ^ Nat.log2 (b ^^^ a) % 2 = 1 := by
  have hne : b ^^^ a ≠ 0 := fun h0 ↦ by
    rw [Nat.xor_eq_zero_iff] at h0
    omega
  generalize ht : Nat.log2 (b ^^^ a) = t
  have hlo : 2 ^ t ≤ b ^^^ a := ht ▸ Nat.log2_self_le hne
  have hhi : b ^^^ a < 2 ^ (t + 1) := ht ▸ Nat.lt_log2_self
  have hdiv : b / 2 ^ (t + 1) ^^^ a / 2 ^ (t + 1) = 0 := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_xor_distrib,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hhi]
  have hhigh : a / 2 ^ (t + 1) = b / 2 ^ (t + 1) := (Nat.xor_eq_zero_iff.mp hdiv).symm
  have hbit : (b ^^^ a).testBit t = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have h1 : (b ^^^ a) / 2 ^ t < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← pow_succ]
      exact hhi
    have h2 : 0 < (b ^^^ a) / 2 ^ t := Nat.div_pos hlo (by positivity)
    omega
  rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hle : a / 2 ^ t ≤ b / 2 ^ t := Nat.div_le_div_right h.le
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hhigh
  refine ⟨by rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; exact hhigh, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ t) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ t) with hb | hb <;>
    simp only [ha, hb, Nat.zero_ne_one, decide_false, decide_true, Bool.xor_self, Bool.false_eq_true]
      at hbit <;> omega

/-- Two positions parting at bit `t` at or above `pd` are in different cap leaves, in order. -/
theorem parting_cap {a b t pd : ℕ} (hpd : pd ≤ t) (h1 : a / 2 ^ (t + 1) = b / 2 ^ (t + 1))
    (ha : a / 2 ^ t % 2 = 0) (hb : b / 2 ^ t % 2 = 1) : a / 2 ^ pd < b / 2 ^ pd := by
  by_contra hge
  have h2 : b / 2 ^ pd / 2 ^ (t - pd) ≤ a / 2 ^ pd / 2 ^ (t - pd) :=
    Nat.div_le_div_right (Nat.le_of_not_lt hge)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add,
    show pd + (t - pd) = t by omega] at h2
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
  omega

end
end LeanVM.Guest.B1.Whir
