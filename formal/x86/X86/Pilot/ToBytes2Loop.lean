module

public import X86.Pilot.ToBytes2Kit

/-!
# `AggregateClaims::to_bytes`: the loops

`Mid` through a walk writing only region 0 off the header and the caller's words (`Mid.walk`); the cuts (`AtC`) and
the loops' heads (`Head`); a turn of either loop (`turn`): the pair's key copied through the frame and appended, then
its message appended from the slice.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg
  X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- The header's offsets, as entries `wordsAvoid` checks a walk's writes against. -/
def hdrW : List (Nat × BitVec 64) := [(24, 0), (32, 0), (40, 0)]

end

section
variable [AllocModel] [XHostV]

/-- At the cut `e`: RSP at the frame's base, the vector holding `bs`. -/
structure AtC (k : Nat) (m : MachineData) (bs : List UInt8) (e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + e)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m bs st.data

/-- **A loop's head** `h` at pair `i` of the `n` from `p`, the vector holding `pre` then the first `i` pairs. -/
structure Head (k : Nat) (m : MachineData) (pre : List UInt8) (p : BitVec 64) (n h i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + h)
  lt : i < n
  r15 : reg st.data .r15 = p + BitVec.ofNat 64 (64 * i)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (64 * n)
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 128
  r13 : reg st.data .r13 = B m + BitVec.ofNat 64 24
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 64
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 96
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m (pre ++ bytesOf m.dmem p (64 * i)) st.data

end

end

end X86.Pilot.ToBytes2
