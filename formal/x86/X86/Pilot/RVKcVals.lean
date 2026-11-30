module

public import X86.Pilot.RVKcWalks

/-!
# `keccak::replay_keccak`: the shape's values

The walks compute `segment_bits`, the first grind's bits and `slot_bits` from the segments `24 / depth` (`segS`) by
`LZCNT` and a 128-bit count of leading zeros. Each is a function of the segment count (`rbpF`, `bitsF`, `slotF`,
`slot1F`), evaluated by `rfl` from the walks' terms and decided against the model for every count up to 24.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Pilot.RVKcWalks

@[expose] public section

def segV (dep : BitVec 64) : BitVec 64 := BinOp.apply .udiv .W64 (BitVec.ofNat 64 24) dep
def satF (x : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) then BitVec.ofNat 64 0 else BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)
def rbpF (sg : BitVec 64) : BitVec 64 := UnOp.apply .lzcnt .W64 (satF sg)
def r13F (sg : BitVec 64) : BitVec 64 := BinOp.apply .sub .W64 (BitVec.ofNat 64 69) (rbpF sg)
def hiF (sg : BitVec 64) : BitVec 64 := BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
  (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (r13F sg) then BitVec.ofNat 64 1
    else BitVec.ofNat 64 0)
def bitsF (sg : BitVec 64) : BitVec 64 := BinOp.apply .sub .W32 (BitVec.ofNat 64 125)
  (if (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (hiF sg) (hiF sg)) (BitVec.ofNat 64 0))) then
    UnOp.apply .trunc .W32 (UnOp.apply .lzcnt .W64 (hiF sg))
  else BinOp.apply .add .W32 (BitVec.ofNat 64 64)
    (UnOp.apply .lzcnt .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (r13F sg))))
def x25F (sg : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .add .W64 sg (BinOp.apply .mul .W64 sg (BitVec.ofNat 64 4)))
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 sg (BinOp.apply .mul .W64 sg (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 4))
def slot1F (sg : BitVec 64) : BitVec 64 := BinOp.apply .sub .W64 (BitVec.ofNat 64 64)
  (UnOp.apply .lzcnt .W64 (BinOp.apply .sub .W64 (x25F sg) (BitVec.ofNat 64 1)))
def slotF (sg : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64 (satF (x25F sg)))

section
variable [Labels]

theorem rbpS_eval (E : Env) : rbpS.eval E = rbpF (segV (E.regs .rdx)) := rfl
theorem r13S_eval (E : Env) : r13S.eval E = r13F (segV (E.regs .rdx)) := rfl
theorem bitsS_eval (E : Env) : bitsS.eval E = bitsF (segV (E.regs .rdx)) := rfl
theorem segS_eval (E : Env) : segS.eval E = segV (E.regs .rdx) := rfl
theorem slotS1_eval (E : Env) : slotS1.eval E = slot1F (E.regs .r14) := rfl
theorem slotS_eval (E : Env) : slotS.eval E = slotF (E.regs .r14) := rfl
theorem r1S_eval (E : Env) :
    r1S.eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 60) (BinOp.apply .sub .W64 (E.regs .r12) (E.regs .rbp)) := rfl

end

theorem rbp_tab : ∀ s < 25, (rbpF (BitVec.ofNat 64 s)).toNat = 64 - log2Ceil s ∧ log2Ceil s ≤ 5 := by
  decide +kernel

theorem r13_tab : ∀ s < 25, r13F (BitVec.ofNat 64 s) = BitVec.ofNat 64 (log2Ceil s + 5) := by
  decide +kernel

theorem bits_tab : ∀ s < 25, (bitsF (BitVec.ofNat 64 s)).toNat % 2 ^ 32 = grindingBits (log2Ceil s + 5) ∧
    (bitsF (BitVec.ofNat 64 s)).toNat % 2 ^ 32 < 256 := by
  decide +kernel

theorem slot_tab : ∀ s < 25, slotF (BitVec.ofNat 64 s) = BitVec.ofNat 64 (log2Ceil (25 * s)) := by
  decide +kernel

theorem slot1_tab : ∀ s < 25, 1 < s → slot1F (BitVec.ofNat 64 s) = BitVec.ofNat 64 (log2Ceil (25 * s)) := by
  decide +kernel

theorem gb46 : grindingBits 46 = 3 := by decide
theorem gb2 : grindingBits 2 = 0 := by decide

/-- The segments as a number. -/
theorem segV_eq (dep : BitVec 64) : segV dep = BitVec.ofNat 64 (24 / dep.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [segV, BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [show 24 % 2 ^ 64 = 24 from rfl]
  have : 24 / dep.toNat ≤ 24 := Nat.div_le_self _ _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))]

theorem seg_le (d : Nat) : 24 / d < 25 := Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- `pack_bits + segment_bits` as the binary computes it. -/
theorem r1_eq {la : BitVec 64} {s : Nat} (hs : s < 25) (hla : 4 ≤ la.toNat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 60) (BinOp.apply .sub .W64 la (rbpF (BitVec.ofNat 64 s))) =
      BitVec.ofNat 64 ((la.toNat - 4 + log2Ceil s) % 2 ^ 64) := by
  obtain ⟨h1, h2⟩ := rbp_tab s hs
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
  have := la.isLt
  omega

end

end X86.Pilot.RVKc
