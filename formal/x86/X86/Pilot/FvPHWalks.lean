module

public import X86.Spec.Kit
public import X86.Pilot.FvPGOpWalks
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of the hints' loop

Region 0 the stack from 16 below the frame (19680 bytes), RSP at 16 at each start. `w169`: the record's buffer at
1920 zeroed, `fill` of eleven words to it. `w307`: the index and the last pc, to 169 or 512 (`nextS`).
-/

namespace X86.Pilot.FvPHWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove
open X86.Pilot.FvPGOpWalks (keepR)

@[expose] public section

def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

sym_walk w169 := run code jumps [] 169 S0

theorem f169 : (w169.S0.reg .rsp == some (.ptr 0 8) && w169.S0.regions == [19680] &&
    w169.S0.reg .rdi == some (.reg .r15) && w169.S0.reg .rsi == some (.ptr 0 1936) &&
    w169.S0.reg .rdx == some (.lit 11) && keepR w169.S0 [.rbx, .r12, .r15] &&
    writesWithin w169.S0 [(0, 8, 16), (0, 1936, 1980)]) = true := by decide +kernel

sym_walk w307 := run code jumps [169, 512] 307 S0

/-- The loop's test at 307: the next index not the count. -/
def nextS : SBool := .not (.cmp .eq .W32 (.bin .add .W32 (.load 0 72 4) (.lit 1)) (.load 0 120 4))

theorem f307 : (w307.S0.reg .rsp == some (.ptr 0 16) && w307.S0.mem == [] &&
    w307.S0.reg .rbx == some (.un .trunc .W32 (.reg .rdi)) &&
    w307.S0.reg .r12 == some (.bin .add .W32 (.load 0 72 4) (.lit 1)) &&
    w307.S0.reg .r15 == some (.ptr 0 10624)) = true := by decide +kernel

end

end X86.Pilot.FvPHWalks
