module

public import FieldAsm.Common.Clmul

/-!
# Quadwords

A 128-bit register as two quadwords, `q2 hi lo`, on either architecture.
-/

@[expose] public section

namespace FieldAsm

open LeanVM.Parameters FieldAsm.Statement

/-- A 128-bit value from its quadwords: `hi` above `lo`. -/
def q2 (hi lo : BitVec 64) : BitVec 128 := hi ++ lo

/-- Bit `i` of `q2 h l`: of `l` below `64`, of `h` up to `128`. -/
theorem getLsbD_q2 (h l : BitVec 64) (i : Nat) :
    (q2 h l).getLsbD i = if i < 64 then l.getLsbD i else (decide (i < 128) && h.getLsbD (i - 64)) := by
  simp only [q2, BitVec.getLsbD_append]
  split
  · rfl
  · by_cases hi : i < 128
    · simp [hi]
    · simp [hi, BitVec.getLsbD_of_ge h (i - 64) (by omega)]

/-- Bit `i` of `q2 h l`, as `getElem`. -/
theorem getElem_q2 (h l : BitVec 64) (i : Nat) (hi : i < 128) :
    (q2 h l)[i] = if hl : i < 64 then l[i] else h[i - 64] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_q2]
  split
  · simp [BitVec.getLsbD_eq_getElem, *]
  · simp [hi, ← BitVec.getLsbD_eq_getElem]

/-- XOR acts quadword by quadword. -/
theorem q2_xor (a b c d : BitVec 64) : q2 a b ^^^ q2 c d = q2 (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_q2]
  split <;> simp [hi]

/-- The low quadword of `q2 h l` is `l`. -/
theorem low_q2 (h l : BitVec 64) : low (q2 h l) = l := BitVec.setWidth_append_eq_right

/-- The high quadword of `q2 h l` is `h`. -/
theorem high_q2 (h l : BitVec 64) : high (q2 h l) = h := BitVec.extractLsb'_append_eq_left

/-- A 128-bit word is its two quadwords. -/
theorem q2_high_low (v : BitVec 128) : q2 (high v) (low v) = v := by
  ext i hi
  rw [getElem_q2]
  split
  · simp [low, *]
  · simp [high, show 64 + (i - 64) = i by omega, BitVec.getLsbD_eq_getElem hi]

/-- The statement's quadwords are `q2`'s. -/
theorem pair_eq_q2 (lo hi : K) : pair lo hi = q2 (bits hi) (bits lo) := rfl

/-- A register whose low quadword is known. -/
theorem exists_eq_q2 {v : BitVec 128} {l : BitVec 64} (h : low v = l) : ∃ u, v = q2 u l :=
  ⟨high v, by rw [← h, q2_high_low]⟩

/-- The low quadword, as each architecture's `take 64` reads it. -/
theorem extractLsb'_eq_low (v : BitVec 128) : v.extractLsb' 0 64 = low v :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

end FieldAsm
