module

public import LeanVM.Privacy.Paths
import LeanVM.Protocol.KeccakHash

/-!
# The field equations for neighbouring paths

At a common parent the fixed guest compares the four digest halves and
forbids a descending bit. The equality mask then includes the current bit.
This file starts with the digits of the bounded query indices and the halves
of actual digests. It assumes no property of the digest function.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

private theorem xor_self (x : E) : x + x = 0 := neg_add_cancel x

private theorem xor_eq_zero (x y : E) : x + y = 0 ↔ x = y :=
  add_eq_zero_iff_eq_neg

/-- The Boolean constraint and the two arithmetic outputs of a routed switch. -/
theorem switch_eq (x y b : E) (h : b * b = b) :
    (b = 0 ∨ b = 1) ∧
    (x + (x + y) * b, y + (x + y) * b) = if b = 1 then (y, x) else (x, y) := by
  have hb : b = 0 ∨ b = 1 := by
    have hz : b * (b - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  refine ⟨hb, ?_⟩
  rcases hb with rfl | rfl
  · simp
  · rw [mul_one, ← add_assoc, xor_self, zero_add,
      add_comm x y, ← add_assoc, xor_self, zero_add, ite_eq_left rfl]

/-- The bit at level `j`, lowest bit first. -/
def digit (q j : ℕ) : E := if q / 2 ^ j % 2 = 0 then 0 else 1

/-- The equality mask after inspecting `n` digits at and above level `j`,
computed from the highest one down. -/
def same (a b : ℕ) : ℕ → ℕ → E
  | _, 0 => 1
  | j, n + 1 => same a b (j + 1) n * (1 + digit a j + digit b j)

private theorem same_digit (a b j : ℕ) :
    1 + digit a j + digit b j =
      if a / 2 ^ j % 2 = b / 2 ^ j % 2 then (1 : E) else 0 := by
  unfold digit
  split_ifs <;> first | omega | simp only [add_zero, zero_add, xor_self]

/-- The mask tests equality of the entire high prefix. -/
theorem same_eq {a b j n : ℕ} (ha : a < 2 ^ (j + n)) (hb : b < 2 ^ (j + n)) :
    same a b j n = if a / 2 ^ j = b / 2 ^ j then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at ha hb
    rw [same, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, ite_eq_left rfl]
  | succ n ih =>
    rw [show j + (n + 1) = j + 1 + n by omega] at ha hb
    rw [same, ih ha hb, same_digit, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    split_ifs <;> first | omega | simp only [mul_one, mul_zero]

/-- All four halves of an ordered pair are compared, two per digest. -/
def digestGate (mask : E) (d e : Digest256) : Prop :=
  mask * ((digestHalves d).1 + (digestHalves e).1) = 0 ∧
    mask * ((digestHalves d).2 + (digestHalves e).2) = 0

private theorem digestGate_iff (mask : E) (d e : Digest256) :
    digestGate mask d e ↔ mask ≠ 0 → d = e := by
  unfold digestGate
  rw [mul_eq_zero, mul_eq_zero, xor_eq_zero, xor_eq_zero]
  constructor
  · rintro ⟨hx, hy⟩ h
    have hd : digestHalves d = digestHalves e := Prod.ext (hx.resolve_left h) (hy.resolve_left h)
    rw [← digestOfScalars_digestScalars d, hd, digestOfScalars_digestScalars]
  · intro h
    by_cases hm : mask = 0
    · exact ⟨.inl hm, .inl hm⟩
    · rw [h hm]
      exact ⟨.inr rfl, .inr rfl⟩

private theorem orderGate_iff (mask : E) (a b j : ℕ) :
    mask * digit a j * (1 + digit b j) = 0 ↔ mask ≠ 0 → a / 2 ^ j % 2 ≤ b / 2 ^ j % 2 := by
  by_cases hm : mask = 0
  · simp [hm]
  rw [mul_assoc, mul_eq_zero, or_iff_right hm, mul_eq_zero, xor_eq_zero, imp_iff_right hm]
  unfold digit
  split_ifs <;> simp <;> omega

/-- The field constraints on consecutive paths, with the row comparison after
the final bit and the ordered child comparison before each bit. -/
def Gates (H : Bytes → Digest256) (height : ℕ) (a b : Opening) : Prop :=
  (∀ j (ha : j < a.leaf.length) (hb : j < b.leaf.length),
    same a.leafIndex b.leafIndex 0 height * (ofK a.leaf[j] + ofK b.leaf[j]) = 0) ∧
  ∀ k < height,
    let mask := same a.leafIndex b.leafIndex (k + 1) (height - (k + 1))
    digestGate mask (leftAt H a k) (leftAt H b k) ∧
    digestGate mask (rightAt H a k) (rightAt H b k) ∧
    mask * digit a.leafIndex k * (1 + digit b.leafIndex k) = 0

private theorem mask_ne_zero {height a b : ℕ} (ha : a < 2 ^ height) (hb : b < 2 ^ height)
    (j : ℕ) (hj : j ≤ height) :
    same a b j (height - j) ≠ 0 ↔ a / 2 ^ j = b / 2 ^ j := by
  rw [same_eq (by rwa [Nat.add_sub_of_le hj]) (by rwa [Nat.add_sub_of_le hj])]
  split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]

/-- For bounded positions and equal-width leaves, these are exactly the
adjacent checks used to reconstruct a native proof. -/
theorem gates_iff {H : Bytes → Digest256} {height : ℕ} {a b : Opening}
    (ha : a.leafIndex < 2 ^ height) (hb : b.leafIndex < 2 ^ height)
    (hl : a.leaf.length = b.leaf.length) :
    Gates H height a b ↔ Adjacent H height a b := by
  have hsame : same a.leafIndex b.leafIndex 0 height ≠ 0 ↔ a.leafIndex = b.leafIndex := by
    simpa using mask_ne_zero ha hb 0 (Nat.zero_le _)
  constructor
  · rintro ⟨hrow, hp⟩
    refine ⟨⟨fun he ↦ List.ext_getElem hl fun j hja hjb ↦ ?_, fun k hk he ↦ ?_⟩,
      fun k hk he ↦ ?_⟩
    · have hw := (mul_eq_zero.mp (hrow j hja hjb)).resolve_left (hsame.mpr he)
      exact congrArg (fun x : E ↦ x.limb 0) ((xor_eq_zero _ _).mp hw)
    · have hn := (mask_ne_zero ha hb (k + 1) hk).mpr he
      exact ⟨(digestGate_iff _ _ _).mp (hp k hk).1 hn,
        (digestGate_iff _ _ _).mp (hp k hk).2.1 hn⟩
    · exact (orderGate_iff _ _ _ _).mp (hp k hk).2.2 ((mask_ne_zero ha hb (k + 1) hk).mpr he)
  · rintro ⟨⟨hleaf, hp⟩, hs⟩
    constructor
    · intro j hja hjb
      rw [mul_eq_zero, xor_eq_zero]
      by_cases he : a.leafIndex = b.leafIndex
      · exact .inr (congrArg ofK (List.getElem_of_eq (hleaf he) hja))
      · exact .inl (by_contra fun hn ↦ he (hsame.mp hn))
    · intro k hk
      have hm := mask_ne_zero ha hb (k + 1) hk
      exact ⟨(digestGate_iff _ _ _).mpr fun hn ↦ (hp k hk (hm.mp hn)).1,
        (digestGate_iff _ _ _).mpr fun hn ↦ (hp k hk (hm.mp hn)).2,
        (orderGate_iff _ _ _ _).mpr fun hn ↦ hs k hk (hm.mp hn)⟩

end LeanVM.Privacy.Paths

end
