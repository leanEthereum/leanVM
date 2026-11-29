module

public import X86.Pilot.VecBytes

/-!
# `VecBytes` at work

Three byte kernels' outputs, each decided bit by bit and read back as values through `vecBit_ok`: a byte unpack of
two loaded vectors (bytes moved), and a `VPSHUFB` of a constant 16-byte table at the low and high nibbles of a
loaded vector (lookups).
-/

namespace X86.Pilot.VecBytesDemo

open X86.Sym X86.Pilot.VecBytes

@[expose] public section

/-- 32 bytes of region `r`. -/
def ld (r : Nat) : VSym := .lanes4 (.load r 0 8) (.load r 8 8) (.load r 16 8) (.load r 24 8)

/-- `VPUNPCKLBW` of regions 0 and 1. -/
def unp : VSym := .bin (.unpack 8 false) .W256 (ld 0) (ld 1)

theorem unp_nf : ∀ i < 32, ∀ t < 8,
    vecBit 8 unp (8 * i + t) = some ⟨false, [.bit (i % 2) (16 * (i / 16) + i % 16 / 2) t]⟩ := by
  decide +kernel

/-- `G_SPILL`, the 16-byte table `VecLanes.gB` lists, in both 128-bit lanes. -/
def tbl : VSym := .lanes4 (.lit VecLanes.G0) (.lit VecLanes.G1) (.lit VecLanes.G0) (.lit VecLanes.G1)

def m0f : VSym :=
  .lanes4 (.lit 0x0f0f0f0f0f0f0f0f) (.lit 0x0f0f0f0f0f0f0f0f) (.lit 0x0f0f0f0f0f0f0f0f) (.lit 0x0f0f0f0f0f0f0f0f)

/-- The table at each byte's low nibble, and at its high nibble (a quadword shift by 4, then the mask). -/
def lo : VSym := .bin .shuffleBytes .W256 tbl (.bin .and .W256 (ld 0) m0f)
def hi : VSym := .bin .shuffleBytes .W256 tbl (.bin .and .W256 (.un (.shrq 4) .W256 (ld 0)) m0f)

def gT : List Nat := (List.range 16).map VecLanes.gB

theorem lo_nf : ∀ i < 32, ∀ t < 8, vecBit 8 lo (8 * i + t) = some ⟨false, [.lut gT 0 i 0 t]⟩ := by
  decide +kernel
theorem hi_nf : ∀ i < 32, ∀ t < 8, vecBit 8 hi (8 * i + t) = some ⟨false, [.lut gT 0 i 4 t]⟩ := by
  decide +kernel

section
variable [Labels]

/-- Byte `i` of the unpack is byte `i / 2` of a region's 16-byte block, alternating regions. -/
theorem unp_byte (E : Env) {i t : Nat} (hi : i < 32) (ht : t < 8) :
    (unp.eval E).getLsbD (8 * i + t) =
      (memByte E.mem0 (E.base (i % 2) + BitVec.ofNat 64 (16 * (i / 16) + i % 16 / 2))).getLsbD t := by
  rw [vecBit_ok E (unp_nf i hi t ht)]
  simp [NF.eval, xorAll, Atom.eval]

/-- Byte `i` of the low-nibble lookup is `G_SPILL` at byte `i`'s low nibble. -/
theorem lo_byte (E : Env) {i t : Nat} (hi : i < 32) (ht : t < 8) :
    (lo.eval E).getLsbD (8 * i + t) = (BitVec.ofNat 8 (gT.getD
      ((memByte E.mem0 (E.base 0 + BitVec.ofNat 64 i)).toNat % 16) 0)).getLsbD t := by
  rw [vecBit_ok E (lo_nf i hi t ht)]
  simp [NF.eval, xorAll, Atom.eval]

end

end

end X86.Pilot.VecBytesDemo
