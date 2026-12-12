module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm.KeccakGkr (KeccakOutAt off)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The arguments spilled before the plain sumcheck. -/
structure BatchWords (m0 : MachineData) (gamma : EW) (st : MachineData) : Prop where
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) m0.regs.X1
  w120 : NativeRustcVm.WordAt st.dmem (loc m0 120) m0.regs.X3
  w128 : NativeRustcVm.WordAt st.dmem (loc m0 128) gamma.c1
  w136 : NativeRustcVm.WordAt st.dmem (loc m0 136) gamma.c0
  w144 : NativeRustcVm.WordAt st.dmem (loc m0 144) m0.regs.X4

/-- At `b10`, the transcript has supplied the point and the opening's 64 slices. -/
structure ReadAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (st : MachineData) : Prop where
  body : Body m0 st
  out : KeccakOutAt st.dmem (oA m0) p sl
  ts : TStateAt st.dmem (tA m0) a t
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  words : BatchWords m0 gamma st
  w104 : NativeRustcVm.WordAt st.dmem (loc m0 104) value.c0
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20 = value.c1
  x22 : st.regs.X22.toBitVec = oA m0
  x24 : st.regs.X24.toBitVec = off (oA m0) 8
  x25 : st.regs.X25 = m0.regs.X0

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
