module

public import X86.Pilot.ToBytes2Entry

/-!
# `AggregateClaims::to_bytes`: the DA tag

From the cut 86: the tag byte tested, the root copied into the scratch when it is `1`, the vector's fullness tested;
to the pushes' cuts (96 for `1`, 112 for `0`) directly or through `grow_one` (`tail`, `grow`).
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

end

section
variable [AllocModel] [XHostV]

/-- At the tail's cuts: RSP at the frame's base, the vector holding `bs`, its length in RBX, `out` in R14. -/
structure AtT (k : Nat) (m : MachineData) (bs : List UInt8) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m bs st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 bs.length
  r14 : reg st.data .r14 = outOf m

/-- The root's copy in the scratch. -/
def RootAt (m : MachineData) (d : DataMem) : Prop :=
  bytesOf d (B m + BitVec.ofNat 64 48) 32 = bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32

omit [XHostV] in
omit [XHostV] in
end

end

end X86.Pilot.ToBytes2
