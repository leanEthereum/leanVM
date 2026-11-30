module

public import X86.Pilot.FvPDefs
public import X86.Pilot.SweepNodeProgram
public import X86.Pilot.SweepTBProgram
public import X86.Pilot.SweepTB2LvProgram
public import X86.Pilot.SweepPS3Program
public import X86.Pilot.SweepJProgram
public import X86.Pilot.DropCall2Program
public import X86.Pilot.DropCall5Program
public import X86.Pilot.DropLoopProgram
public import X86.Code.F.Fill_28bc93f7
public import X86.Code.F.String_078c388f
public import X86.Code.F.Read_c1934bed
public import X86.Code.F.Scheme_path_range_62f08758
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Code.F.From_3aa22174

/-!
# `leanvm_fv_prove`'s callees

`Calls`: the contracts of the functions `leanvm_fv_prove` calls, as their program theorems state them, at their
labels: `Reader::fill`, `Reader::string`, `LayerSignature::read`, `path_range`, the vectors' `grow_one` and
`reserve`, `__rust_alloc`, the drops (`AggregateClaims`, `AggregateProof`, `Program`, the children's vector, the
hints', the Merkle paths'), `memcpy`, libc's `malloc` and `free`; `__aggregate_with` over the node's models `M.F`
(`Kn` bytes of stack, `Kc` for its callees); `AggregateClaims::to_bytes` and `AggregateProof::to_bytes`, each keeping
every registry entry at a byte of data memory at its entry; `Program::from` (`IsaFrom`'s contract).
-/

namespace X86.Pilot.FvPCalls

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropCall X86.Pilot.DropCallSeq X86.Pilot.FvPModel

@[expose] public section

end

end X86.Pilot.FvPCalls
