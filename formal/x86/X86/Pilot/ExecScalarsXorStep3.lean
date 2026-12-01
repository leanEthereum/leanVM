module

public import X86.Pilot.ExecScalarsXorStep1

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's `put`

`wX3` from the second read's return: the tag's test (`MUL`'s product) refuted by the tag 0, the XOR of the two words,
then `Mem::put(fp + c, va ^ vb)` by `PutSpec`.
-/

namespace X86.Pilot.ExecScalarsXorStep3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsPutLink
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsXorStep3
