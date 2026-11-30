module

public import X86.Pilot.FvPSteps
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Leanvm_fv_prove
public import X86.Sym
public import X86.Spec.EnvKit
public import X86.Sym.ByteChain
public import X86.Pilot.FvPNodeOwn
public import X86.Pilot.FvPOutErr
public import X86.Pilot.FvPOutWalks
public import X86.Pilot.FvPOut
public import X86.Pilot.FvPXAt
public import X86.Pilot.SweepFTProgram

/-!
# Sweep FV: `leanvm_fv_prove` in the program

`fv_entry::leanvm_fv_prove` (`Leanvm_fv_prove`) by `FvPCuts.spec`: its proved callees discharged by their program
theorems, libc's allocator succeeding; `__aggregate_with` by `SweepNodeProgram.nodeAggregateWith` (given its own
hypotheses: `dispatch`'s contract, the node's unproved callees, its steps); `Program::from` by `isaFrom` and both
`to_bytes` by `toBytes2Lv` and `toBytesLv` (no live block ending at the top of the address space, `Sd.TopOk`); left
as hypotheses: the function's steps (`FvLeft`: the interface's steps but `NodeOk`, `OutOk`, `RetOk` and `ErrOk`,
which `FvPNodeOk`, `FvPOut` and `FvPRet` prove, and the guest's at 0, 157 and 512, `FvPG.g0Ok`, `FvPG.gh0Ok` and
`FvPHd.ghdOk`, a hint record's read, error and exit, `FvPH.hFill`, `FvPH.hErr` and `FvPH.s307`; the decoded data
at the node's call, `FvPNode.NodeX`, by `FvPX.nodeX`) and the node's stack covering its callees' (`1424 + Kc ≤ Kn`).
-/

namespace X86.Pilot

open X86.Pilot.DropCall X86.Pilot.DropCallSeq X86.Pilot.FvPModel

@[expose] public section

end

end X86.Pilot
