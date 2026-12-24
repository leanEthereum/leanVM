module

public import Elf.X64.Sym.Basic

/-!
# `decode_op`'s bit-vector facts

The facts `KECCAK`'s walk terms need: a byte merged into a word (`getLsbD_replaceLow8`), a sum or a
product that is a shift (`add_self_shl`, `mul4`, `mul8`), and the step from a goal over a narrow
bit-vector to a check over its values (`forall_bv`), which `heavy_decide` closes.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

public section

theorem add_self_shl {n : Nat} (y : BitVec n) : y + y = y <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]

theorem mul8 (y : BitVec 64) : y * 8#64 = y <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem mul4 (y : BitVec 64) : y * 4#64 = y <<< 2 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- The bits of a word whose low byte is replaced. -/
@[simp] theorem getLsbD_replaceLow8 (x : BitVec 64) (y : BitVec 8) (i : Nat) :
    (x.replaceLow y).getLsbD i = if i < 8 then y.getLsbD i else (decide (i < 64) && x.getLsbD i) := by
  unfold BitVec.replaceLow BitVec.drop
  rw [BitVec.getLsbD_setWidth]
  change (decide (i < 64) && (BitVec.extractLsb' 8 (64 - 8) x ++ y).getLsbD i) = _
  rw [BitVec.getLsbD_append]
  split <;> rename_i h
  · have : i < 64 := by omega
    simp [this]
  · rw [BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64, show 8 + (i - 8) = i by omega, show i - 8 < 64 - 8 by omega]
    · simp [h64]

@[simp] theorem getElem_replaceLow8 (x : BitVec 64) (y : BitVec 8) (i : Nat) (h : i < 64) :
    (x.replaceLow y)[i] = if i < 8 then y.getLsbD i else x[i] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_replaceLow8, BitVec.getLsbD_eq_getElem h]
  simp [h]

/-- A shift count below `32`, as `shiftCount` masks it. -/
theorem mask31 {i : Nat} (hi : i < 32) : i % 256 &&& 31 = i := by
  rw [Nat.mod_eq_of_lt (by omega : i < 256)]
  exact (Nat.and_two_pow_sub_one_eq_mod i 5).trans (Nat.mod_eq_of_lt hi)

/-- A statement about every `w`-bit vector, from one about every value below `2 ^ w`. -/
theorem forall_bv {w : Nat} {P : BitVec w → Prop} (h : ∀ n < 2 ^ w, P (BitVec.ofNat w n)) :
    ∀ p, P p := fun p ↦ by
  simpa using h p.toNat p.isLt

/-- A word below `N` is the word of a number below `N`. -/
theorem exists_ofNat {x : BitVec 64} {N : Nat} (h : x.toNat < N) :
    ∃ n < N, x = BitVec.ofNat 64 n :=
  ⟨x.toNat, h, by simp⟩

end

end ProverX64V3Clmul.Shim.DecodeOp
