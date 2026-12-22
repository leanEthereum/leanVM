module

public import ProverAsm.Keccak.X64.HashMany.PartHead

/-!
# The partial word's calls

The values the partial word's walks compute (`pw_slots`: the tail's whole words' end `X = blk + 8 w`,
the inputs' tails, the bytes left), their bounds checks' forms (`pw_atoms`), and the steps of the
partial word: from `p1C` to the padding's head when the tail has no partial word, else to the first
`memcpy`; after each call to the next; after the last to the padding's head.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

@[expose] public section

/-- The tail's whole words' end: `blk + (tail & 248)`. -/
def xS : Sym := .bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))

end

public section

theorem slotV_pw : slotV 1088 = xS ∧ slotV 1072 = .bin .add .W64 xS (.var 3) ∧
    slotV 1064 = .bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2)) ∧
    slotV 1056 = .bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 1080 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) xS ∧
    slotV 648 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 xS (.var 3)) ∧
    slotV 640 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 632 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))) ∧
    slotV 1136 = .bin .and .W32 (.un .trunc .W32 tailS) (.lit 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem and248 : ∀ y < 136, y &&& 248 = 8 * (y / 8) := by decide +kernel

theorem and7 : ∀ y < 136, y &&& 7 = y % 8 := by decide +kernel

section
variable [Kraken.Labels] {E : Env} {L : Nat}

/-- **The partial word's values** over `len` (`L`): the whole words' end `X`, the inputs' tails
from the group's base, what is left after them. -/
theorem pw_slots (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    let X := 136 * (L / 136) + 8 * (L % 136 / 8)
    (slotV 1088).eval E = BitVec.ofNat 64 X ∧ (slotV 1072).eval E = BitVec.ofNat 64 (X + L) ∧
    (slotV 1064).eval E = BitVec.ofNat 64 (X + 2 * L) ∧
    (slotV 1056).eval E = BitVec.ofNat 64 (X + 3 * L) ∧
    (slotV 1080).eval E = BitVec.ofNat 64 (4 * L - X) ∧
    (slotV 648).eval E = BitVec.ofNat 64 (3 * L - X) ∧
    (slotV 640).eval E = BitVec.ofNat 64 (2 * L - X) ∧
    (slotV 632).eval E = BitVec.ofNat 64 (L - X) ∧
    (slotV 1136).eval E = BitVec.ofNat 64 (L % 136 % 8) := by
  intro X
  have hb := blk_toNat h3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := slotV_pw
  have hdm := Nat.div_add_mod L 136
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  have h8 := Nat.div_add_mod (L % 136) 8
  have ht : (tailS.eval E).toNat = L % 136 := by
    simp only [tailS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, h3, hb]
    omega
  have hx : (xS.eval E).toNat = X := by
    simp only [xS, Sym.eval, BinOp.apply, low, ext, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ofNat, ht, hb, Width.bits]
    rw [Nat.mod_eq_of_lt (show L % 136 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 248 < 2 ^ 32 by omega),
      and248 _ hml]
    have : 8 * (L % 136 / 8) ≤ L % 136 := by omega
    omega
  have hxL : X ≤ L := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply toNat_eq_ofNat
  · rw [e1, hx]
  · rw [e2]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, h3, hx]; omega
  · rw [e3]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e4]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e5]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e6]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e7]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e8]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e9]
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, ht, Width.bits]
    have h32 : L % 136 < 2 ^ 32 := by omega
    have h64 : L % 136 < 2 ^ 64 := by omega
    simp only [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show 7 < 2 ^ 32 by omega),
      and7 _ hml]
    omega

end

end

end ProverAsm.Keccak.X64.HashMany
