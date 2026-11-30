module

public import X86.Spec.Kit
public import X86.Pilot.FvPOutWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the hints' loop's error

Region 0 the stack from 16 below the frame, RSP at 16 at each start. From 1084: the result's slot set (`w1084`, cut
at 1086), `Drop_4` of the groups (`w1086`: the buffer's word to RBX and RDI, the count to RSI), the groups' buffer's
`free` if allocated (`w1090`, RBX the buffer); then the instructions' buffer's (`FvPGOpWalks.w1094`).
-/

namespace X86.Pilot.FvPHErrWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPOutWalks (csK)

@[expose] public section

def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

sym_walk w1084 := run code jumps [1086] 1084 S0
sym_walk w1086 := run code jumps [] 1086 S0
sym_walk w1090 := run code jumps [1094] 1090 S0

theorem f1084 : (w1084.S0.reg .rsp == some (.ptr 0 16) && writesWithin w1084.S0 [(0, 11808, 11816)]) = true := by
  decide +kernel

theorem f1086 : (w1086.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1086.S0 [(0, 8, 16)] &&
    w1086.S0.reg .rdi == some (.load 0 6408 8) && w1086.S0.reg .rsi == some (.load 0 6416 8) &&
    w1086.S0.reg .rbx == some (.load 0 6408 8)) = true := by decide +kernel

theorem f1090 : (w1090.S0.reg .rsp == some (.ptr 0 16) && w1090.S0.mem == [] && csK w1090.S0 &&
    w1090.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1090.S1 [(0, 8, 16)] && csK w1090.S1 &&
    w1090.S1.reg .rdi == some (.reg .rbx)) = true := by decide +kernel

end

end X86.Pilot.FvPHErrWalks
