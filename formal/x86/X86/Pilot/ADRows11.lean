module

public import X86.Pilot.ADRows7
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the buffer checked (398 to 403)

The walk `v398`: the null pointer's trap refuted, the capacity `13 P` stored at frame offset 0: `B403`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Before `dispatch`** (403): the buffer in RBX, its capacity at frame offset 0. -/
structure B403 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 403)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  p0 : P ≠ 0
  pm : Mapped st.data.dmem P (208 * per m)
  pn : NoWrap P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbx : st.data.regs.get64 .rbx = P
  rdi : st.data.regs.get64 .rdi = ptrAt st.data.dmem (fa m 208)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (13 * per m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (208 * per m)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * per m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (3072 * per m)
  ws : WordsAt st.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (80, BitVec.ofNat 64 1024),
    (184, ptrAt st.data.dmem (fa m 208)), (192, BitVec.ofNat 64 1024)]

end

end

end X86.Pilot.ADRows
