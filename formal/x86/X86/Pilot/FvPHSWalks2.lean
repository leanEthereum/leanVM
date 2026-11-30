module

public import X86.Pilot.FvPHSWalks
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the hints' store, the last group full

`w239` (`S239`, region 1 the element, R15 its end): the restores after `grow_one`, to 250.
-/

namespace X86.Pilot.FvPHSWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPGOpWalks (keepR tr)

@[expose] public section

def S239 : SState := (init [19680, 32] [(.rsp, .ptr 0 16)]).withAlias (.reg .r15) 1 32

sym_walk w239 := run code jumps [250] 239 S239

theorem f239 : (w239.S0.reg .rsp == some (.ptr 0 16) && w239.S0.mem == [] && w239.S0.regions == [19680, 32] &&
    keepR w239.S0 [.r14, .r15] && w239.S0.reg .rax == some (.load 1 16 8) &&
    w239.S0.reg .rcx == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) &&
    w239.S0.reg .rdx == some (.load 0 112 4) && w239.S0.reg .rdi == some (.load 0 96 4) &&
    w239.S0.reg .rbx == some (.load 0 32 8) && w239.S0.reg .r8 == some (.reg .r12) &&
    w239.S0.reg .r9 == some (.reg .rbx) && w239.S0.reg .r10 == some (tr .W32 .rbp) &&
    w239.S0.reg .r11 == some (.reg .r13) && w239.S0.reg .r13 == some (.load 0 56 8)) = true := by decide +kernel

end

end X86.Pilot.FvPHSWalks
