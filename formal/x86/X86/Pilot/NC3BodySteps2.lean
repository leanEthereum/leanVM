module

public import X86.Pilot.NC3BodySteps1

/-!
# `product::polynomial`'s pool task (`New_call_3`): from `Layer::state` to row 0's head

Back from `Layer::state` (127): the block to frame word 224, `memset` of `e` (frame 736, 10240 bytes); back from it
(132): the rows' counters, to row 0's head (145) (`s127`).
-/

namespace X86.Pilot.NC3BodySteps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface X86.Pilot.NC3BodySteps1
open X86.Pilot.NC3BodyWalks1

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem bitsT_zero {m : MachineData} {j : Nat} {d : DataMem} {bp : BitVec 64} : BitsT m j d bp 0 0 :=
  fun _ _ h0 _ h => by omega

/-- Back from `memset` of `e` (132). -/
structure M132 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 132)
  bk : Bk c m i j d0 sp bp st
  r15 : st.data.regs.get64 .r15 = 38400
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  w152 : fw m st.data.dmem 152 = BitVec.ofNat 64 (j + 1)
  w176 : fw m st.data.dmem 176 = mN m
  w184 : fw m st.data.dmem 184 = mpP m
  w224 : fw m st.data.dmem 224 = blkT m j

end

end X86.Pilot.NC3BodySteps2
