module

public import X86.Pilot.ToBytesKit
public import X86.Pilot.ToBytesWalksA
public meta import X86.Sym

/-!
# `write_phase`: its head

`ph0`: from `A102`, `w102` reads the phase's header and its first path's height and leaf width (the asserts' traps
excluded by `PhaseOk`), saves the phase's slots and enters the insertion with `distinct` empty (`A131 0`, capacity
0, the dangling pointer 8).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

theorem wN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.isLt).symm

theorem pA0 (m : MachineData) (p : Nat) : pA m p 0 = phP m p := by
  simp only [pA, Nat.mul_zero]
  exact BitVec.add_zero _

theorem dlI0 (m : MachineData) (p : Nat) : dlI m p 0 = [] := rfl

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.ToBytes
