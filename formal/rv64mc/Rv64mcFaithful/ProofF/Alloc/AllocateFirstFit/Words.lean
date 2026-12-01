/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Words

  The words `allocate_first_fit` computes, as numbers: the aligned size (`(size + 7) & !7` of `max size 16`), the
  aligned address (`(align - 1 + addr) & -align`, the address itself for an 8-aligned hole and an alignment dividing
  8), the back hole's address (`(end + 7) & !7`), and `Layout`'s validity check, which fails only for a size above
  `2^63 - align`.

  ## Main results

  * `natMask`, `dvd8`, `dvd8w`, `toNat_and_neg`: a mask of the low bits, as `x - x % 2^j`
  * `align_and`, `back_and`, `toNat_alignS`, `alignS_16`, `check_big`
  * `memNat_word`: `memNat` at a word's number
-/

import Rv64mc.Heap.Llff
import Rv64mc.Heap.Frame

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

theorem natMask (x j : Nat) (hj : j ≤ 64) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 2 ^ j) = x - x % 2 ^ j := by
  have h1 : 2 ^ 64 - 2 ^ j = (2 ^ (64 - j) - 1) <<< j := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hj]
  have h2 : x - x % 2 ^ j = (x >>> j) <<< j := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := Nat.div_add_mod x (2 ^ j); rw [Nat.mul_comm] at this; omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : j ≤ i
  · by_cases h64 : i < 64
    · simp [hi, Nat.add_sub_cancel' hi]; omega
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, Nat.add_sub_cancel' hi, this]
  · simp [hi]

/-- An alignment dividing 8 is `2^j`, `j ≤ 3`. -/
theorem dvd8 {a : Nat} (h : a ∣ 8) : ∃ j ≤ 3, a = 2 ^ j := by
  have : a ≤ 8 := Nat.le_of_dvd (by decide) h
  have : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by interval_cases a <;> omega
  rcases this with rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]

/-- An alignment dividing 8, as a word. -/
theorem dvd8w {a : Word} (h : a.toNat ∣ 8) : a = 1#64 ∨ a = 2#64 ∨ a = 4#64 ∨ a = 8#64 := by
  have : a.toNat ≤ 8 := Nat.le_of_dvd (by decide) h
  have : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 := by
    generalize a.toNat = x at *; interval_cases x <;> omega
  rcases this with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;>
    exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

/-- `x & -a` for an alignment `a` dividing 8: `x` rounded down to a multiple of `a`. -/
theorem toNat_and_neg (x a : Word) (ha : a.toNat ∣ 8) :
    (x &&& (0#64 - a)).toNat = x.toNat - x.toNat % a.toNat := by
  obtain ⟨j, hj, hja⟩ := dvd8 ha
  have hpos : 0 < a.toNat := by rw [hja]; exact Nat.two_pow_pos j
  have hle : a.toNat ≤ 8 := Nat.le_of_dvd (by decide) ha
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, hja]
  have : (2 ^ 64 - 2 ^ j + 0 % 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - 2 ^ j := by
    have : 2 ^ j ≤ 8 := hja ▸ hle
    have : 0 < 2 ^ j := hja ▸ hpos
    omega
  rw [this]
  exact natMask _ _ (by omega) x.isLt

/-- **The aligned address of an 8-aligned hole** for an alignment dividing 8 is the hole's. -/
theorem align_and (a c : Word) (ha : a.toNat ∣ 8) (hc : c.toNat % 8 = 0) (hlt : c.toNat < 2 ^ 63) :
    a + 18446744073709551615#64 + c &&& 0#64 - a = c := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_neg _ _ ha]
  have hle : a.toNat ≤ 8 := Nat.le_of_dvd (by decide) ha
  have hpos : 0 < a.toNat := Nat.pos_of_ne_zero fun h => by rw [h] at ha; exact absurd ha (by decide)
  have hv : (a + 18446744073709551615#64 + c).toNat = a.toNat - 1 + c.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hv]
  have hca : c.toNat % a.toNat = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hc))
  have : (a.toNat - 1 + c.toNat) % a.toNat = a.toNat - 1 := by
    rw [Nat.add_mod, hca, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The back hole's address**: `(e + 7) & !7` of an 8-aligned end `e`. -/
theorem back_and (e : Word) (he : e.toNat % 8 = 0) :
    e + 7#64 &&& 18446744073709551608#64 = e := by
  apply BitVec.eq_of_toNat_eq
  have := toNat_and_neg (e + 7#64) 8#64 (by decide)
  rw [show (0#64 - 8#64 : Word) = 18446744073709551608#64 by decide] at this
  rw [this, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- **The aligned size** of a size above 16: `alignSize`. -/
theorem toNat_alignS (x : Word) (h16 : 16 < x.toNat) (hlt : x.toNat < 2 ^ 63) :
    (x + 7#64 &&& 18446744073709551608#64).toNat = alignSize x.toNat := by
  have := toNat_and_neg (x + 7#64) 8#64 (by decide)
  rw [show (0#64 - 8#64 : Word) = 18446744073709551608#64 by decide] at this
  rw [this, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, alignSize, alignUp, minSize]
  rw [Nat.max_eq_left (by omega)]
  omega

/-- The aligned size of a size at most 16. -/
theorem alignS_16 (x : Nat) (h : x ≤ 16) : alignSize x = 16 := by
  simp only [alignSize, alignUp, minSize]; rw [Nat.max_eq_right h]

/-- **`Layout`'s validity check** fails, for an alignment dividing 8, only for a size above `2^63 - align`. -/
theorem check_big (a S : Word) (ha : a.toNat ∣ 8)
    (h : ¬BinOp.ult.eval 0#64 (a &&& a + 18446744073709551615#64) |||
      BinOp.ult.eval (9223372036854775808#64 - a) S = 0#64) : 2 ^ 63 - a.toNat < S.toNat := by
  rcases dvd8w ha with rfl | rfl | rfl | rfl <;>
    simp [BinOp.eval, BitVec.ult] at h ⊢ <;> omega

theorem memNat_word (m : MachineState) (a : Word) : memNat m a.toNat = (m.getMem a).toNat := by
  simp [memNat]

end Rv64mc.ProofF.Alloc.AllocateFirstFit
