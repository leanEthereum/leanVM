module

public import X86.Pilot.LayModel

/-!
# `transform_block`: `layers`' model is `tic`'s top layers

`layers` on the `2^g` chunks of `nn` words (`g ≤ 3`) runs `tic`'s top `g` layers (`lay_tic`): each word position's
column under `layers`' pairs (`colF` over `preP`) is `tic` on that column (`col_tic`, decided per `g` by unfolding),
and `tic` on `nn`-word rows acts on each column alone (`tic_col`). The twiddle indices meet in the form
`c ||| x <<< i` (`or_shl`: `c ||| x <<< i = x <<< i + c` for `c < 2^i`).
-/

namespace X86.Pilot.TfB

open X86.Pilot.TransformCache X86.Pilot.Lay

@[expose] public section

/-! ## Indices -/

theorem shl_and {x : BitVec 64} {i c : Nat} (hc : c < 2 ^ i) : x <<< i &&& BitVec.ofNat 64 c = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h : b < i
  · simp [h]
  · have : c.testBit b = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

/-- **The index lemma**: `c ||| x <<< i = x <<< i + c` for `c < 2^i`. -/
theorem or_shl {x : BitVec 64} {i c : Nat} (hc : c < 2 ^ i) :
    BitVec.ofNat 64 c ||| x <<< i = x <<< i + BitVec.ofNat 64 c := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ (shl_and hc), BitVec.or_comm]

theorem shl_eq_mul (x : BitVec 64) (i : Nat) : x <<< i = x * BitVec.ofNat 64 (2 ^ i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

theorem shl_add_self (x : BitVec 64) (i : Nat) : x <<< i + x <<< i = x <<< (i + 1) := by
  rw [shl_eq_mul, shl_eq_mul, ← BitVec.mul_add, ← BitVec.ofNat_add, Nat.pow_succ, Nat.mul_two]

theorem self_add_self (x : BitVec 64) : x + x = x <<< 1 := by
  have := shl_add_self x 0
  rwa [BitVec.shiftLeft_zero] at this

theorem shl_add_one (x : BitVec 64) (i : Nat) : x <<< (i + 1) + 1#64 = 1#64 ||| x <<< (i + 1) :=
  (or_shl (c := 1) (Nat.one_lt_two_pow (by omega))).symm

theorem or_add_self {x : BitVec 64} {i c : Nat} (hc : c < 2 ^ i) :
    (BitVec.ofNat 64 c ||| x <<< i) + (BitVec.ofNat 64 c ||| x <<< i) = BitVec.ofNat 64 (2 * c) ||| x <<< (i + 1) := by
  have h2 : 2 * c < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  rw [or_shl hc, or_shl h2, ← shl_add_self, Nat.two_mul, BitVec.ofNat_add]
  ac_rfl

theorem or_add_self1 {x : BitVec 64} {i c : Nat} (hc : c < 2 ^ i) :
    (BitVec.ofNat 64 c ||| x <<< i) + (BitVec.ofNat 64 c ||| x <<< i) + 1#64 =
      BitVec.ofNat 64 (2 * c + 1) ||| x <<< (i + 1) := by
  have h2 : 2 * c + 1 < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  rw [or_add_self hc, or_shl (by omega : 2 * c < 2 ^ (i + 1)), or_shl h2, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Columns -/

/-- `tic` on rows of `nn` words acts on each column alone. -/
theorem tic_col (tw : Nat → BitVec 64 → BitVec 64) {nn w : Nat} (hw : w < nn) :
    ∀ (g L : Nat) (x : BitVec 64) (f : Nat → BitVec 64) (k : Nat), k < 2 ^ g →
      tic tw nn g L x f (k * nn + w) = tic tw 1 g L x (fun k' => f (k' * nn + w)) k
  | 0, _, _, _, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    simp [tic]
  | g + 1, L, x, f, k, hk => by
    simp only [tic, Nat.one_mul]
    have e : ∀ k', (k' + 2 ^ g) * nn + w = k' * nn + w + nn * 2 ^ g := fun k' => by
      rw [Nat.add_mul, Nat.mul_comm (2 ^ g)]; omega
    by_cases h : k < 2 ^ g
    · have h1 : k * nn + w < nn * 2 ^ g := by
        have := Nat.mul_le_mul_right nn (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul, Nat.mul_comm (2 ^ g)] at this; omega
      simp only [h1, h, ↓reduceIte]
      rw [tic_col tw hw g (L + 1) (x + x) _ k h]
      exact congrArg (fun F => tic tw 1 g (L + 1) (x + x) F k) (funext fun k' => by simp only [e])
    · have h1 : ¬ k * nn + w < nn * 2 ^ g := by
        have := Nat.mul_le_mul_right nn (Nat.le_of_not_lt h)
        rw [Nat.mul_comm (2 ^ g)] at this; omega
      have h2 : k * nn + w - nn * 2 ^ g = (k - 2 ^ g) * nn + w := by
        rw [Nat.sub_mul, Nat.mul_comm (2 ^ g)]
        have := Nat.mul_le_mul_right nn (Nat.le_of_not_lt h)
        rw [Nat.mul_comm (2 ^ g)] at this; omega
      simp only [h1, h, ↓reduceIte, h2]
      rw [tic_col tw hw g (L + 1) (x + x + 1) _ (k - 2 ^ g) (by rw [Nat.pow_succ] at hk; omega)]
      exact congrArg (fun F => tic tw 1 g (L + 1) (x + x + 1) F (k - 2 ^ g)) (funext fun k' => by simp only [e])

/-- `layers`' pairs on a column are `tic`'s top `g` layers, `1 ≤ g ≤ 3`. -/
theorem col_tic (tw : Nat → BitVec 64 → BitVec 64) (L : Nat) (x : BitVec 64) (c : Nat → BitVec 64) {g k : Nat}
    (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (hk : k < 2 ^ g) : colF (preP tw g L x g) c k = tic tw 1 g L x c k := by
  have a1 : x <<< 1 + 1#64 = 1#64 ||| x <<< 1 := (or_shl (by decide)).symm
  have a2 : x <<< 2 + 1#64 = 1#64 ||| x <<< 2 := (or_shl (by decide)).symm
  have o1 : (1#64 ||| x <<< 1) + (1#64 ||| x <<< 1) = 2#64 ||| x <<< 2 := or_add_self (by decide)
  have o2 : (1#64 ||| x <<< 1) + (1#64 ||| x <<< 1) + 1#64 = 3#64 ||| x <<< 2 := or_add_self1 (by decide)
  have o3 : (2#64 ||| x <<< 2) + 1#64 = 3#64 ||| x <<< 2 := by rw [o1.symm, o2]
  obtain rfl | rfl | rfl : g = 1 ∨ g = 2 ∨ g = 3 := by omega
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp (config := {decide := true}) [preP, pairsI, pr, hf, colF, stepC, tic]
  · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals simp (config := {decide := true}) [preP, pairsI, pr, hf, colF, stepC, tic, self_add_self, a1]
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals simp (config := {decide := true}) [preP, pairsI, pr, hf, colF, stepC, tic, self_add_self,
      Nat.add_assoc, a1, a2, o1, o3]

/-- **`layers` is `tic`'s top layers**: word `w` of chunk `k` after `layers`' pairs is `tic`'s. -/
theorem lay_tic (tw : Nat → BitVec 64 → BitVec 64) {g nn : Nat} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (L : Nat)
    (x : BitVec 64) (f : Nat → BitVec 64) {k w : Nat} (hk : k < 2 ^ g) (hw : w < nn) :
    colF (preP tw g L x g) (fun k' => f (k' * nn + w)) k = tic tw nn g L x f (k * nn + w) := by
  rw [col_tic tw L x _ hg1 hg3 hk, tic_col tw hw g L x f k hk]

end

end X86.Pilot.TfB
