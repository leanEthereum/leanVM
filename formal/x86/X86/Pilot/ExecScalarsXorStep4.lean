module

public import X86.Pilot.ExecScalarsXorStep1

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's `bump_access_counts`

`wX4` from `put`'s return: its fault branch refuted (RAX zero), the three cells stored at frame offset 64, table 0 in
RBX (the tag 0), then `bump_access_counts(&[ca, cb, cc], &mut row[2..5])` by `BumpSpec`, the counts before the bumps
at frame offset 520.
-/

namespace X86.Pilot.ExecScalarsXorStep4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem u32s_three (d : DataMem) (F : BitVec 64) (o : Nat) :
    u32s d (at' F o) 3 = [u32 d (at' F o), u32 d (at' F (o + 4)), u32 d (at' F (o + 8))] := by
  unfold u32s
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    at_at, Nat.mul_zero, Nat.add_zero]

variable [AllocModel] [XHostV]

end

end X86.Pilot.ExecScalarsXorStep4
