module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model
open NativeRustcVm (Region WordAt EWAt)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm.KeccakGkr (KeccakOutAt off)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The spill slots kept from the entry through the first read and slice construction. -/
structure BatchWords (m0 : MachineData) (gamma : EW) (st : MachineData) : Prop where
  instPtr : WordAt st.dmem (loc m0 128) m0.regs.X1
  claimPtr : WordAt st.dmem (loc m0 136) m0.regs.X4
  firstPtr : WordAt st.dmem (loc m0 144) m0.regs.X3
  gammaAt : EWAt st.dmem (loc m0 328) gamma

/-- At `b7`, the transcript has supplied the point and the opening's 64 slices. -/
structure ReadAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (st : MachineData) : Prop where
  body : Body m0 st
  out : KeccakOutAt st.dmem (oA m0) p sl
  ts : TStateAt st.dmem (tA m0) a t
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  words : BatchWords m0 gamma st
  x19 : st.regs.X19 = value.c1
  x20 : st.regs.X20 = value.c2
  x21 : st.regs.X21 = value.c0
  x22 : st.regs.X22.toBitVec = oA m0
  x23 : st.regs.X23.toBitVec = off (oA m0) 8
  x26 : st.regs.X26 = m0.regs.X2
  x29 : st.regs.X29 = m0.regs.X7

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
