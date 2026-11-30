module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's walks

Region 0 is the frame from its return slot (`SF`). `wJ1`: the arm (658) through the three cells' bound checks
(`OutOfMemory`, 734, cuts) to `Mem::read(c)` (back at 676). `wJ2`: `NotInK` (1007, a cut) or `Mem::read(d)`; `wJ3`:
1012 or `Mem::read(f)`; `wJ4`: 1017 or `bump_access_counts` of the three cells (frame offsets 64 to 76, the counts to
520). `wJ5` (with the program's header a region, at the frame word 24): `c = 0` to the row (869), else
`GPow::log_below(d, B)`. `wJ6`: `NotAGPower` (1033) or `pc` saved at 60 and `GPow::log_below(f, MAX_CELLS)`. `wJ7`:
1038 or the row (869), the next `fp` in EBP.
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The frame and the program's header (at frame word 24). -/
def SJ : SState := (init [1752, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 32 8) 1 0

sym_walk wJ1 := run code jumps [734] 658 SF
sym_walk wJ2 := run code jumps [1007] 676 SF
sym_walk wJ3 := run code jumps [1012] 682 SF
sym_walk wJ4 := run code jumps [1017] 688 SF
sym_walk wJ5 := run code jumps [869] 700 SJ
sym_walk wJ6 := run code jumps [1033] 710 SF
sym_walk wJ7 := run code jumps [1038, 869] 718 SF

/-- `cA` (`c`'s cell, R13), `cB` (R12), `cC` (R15) as `ExecScalarsXor` names them. -/
theorem wJ1_f3 : (wJ1.S3.reg .rsp == some (.ptr 0 0) && wJ1.S3.regions == [1752] &&
    writesWithin wJ1.S3 [(0, 0, 8), (0, 56, 64)] && loadSym wJ1.S3.mem 0 56 8 == .reg .r11 &&
    wJ1.S3.reg .rdi == some (.ptr 0 280) && wJ1.S3.reg .rbx == some (.ptr 0 280) &&
    wJ1.S3.reg .rsi == some (.un .trunc .W32 cA) && wJ1.S3.reg .r13 == some cA && wJ1.S3.reg .r12 == some cB &&
    wJ1.S3.reg .r15 == some cC && ([Reg64.r14].all fun q => wJ1.S3.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ2_f1 : (wJ2.S1.reg .rsp == some (.ptr 0 0) && wJ2.S1.regions == [1752] &&
    writesWithin wJ2.S1 [(0, 0, 8)] && wJ2.S1.reg .rsi == some (.un .trunc .W32 (.reg .r12)) &&
    wJ2.S1.reg .rdi == some (.reg .rbx) && wJ2.S1.reg .rbp == some (.reg .rax) &&
    ([Reg64.rbx, .r12, .r13, .r14, .r15].all fun q => wJ2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ3_f1 : (wJ3.S1.reg .rsp == some (.ptr 0 0) && wJ3.S1.regions == [1752] &&
    writesWithin wJ3.S1 [(0, 0, 8), (0, 16, 24)] && loadSym wJ3.S1.mem 0 16 8 == .reg .rax &&
    wJ3.S1.reg .rsi == some (.un .trunc .W32 (.reg .r15)) && wJ3.S1.reg .rdi == some (.reg .rbx) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wJ3.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ4_f1 : (wJ4.S1.reg .rsp == some (.ptr 0 0) && wJ4.S1.regions == [1752] &&
    writesWithin wJ4.S1 [(0, 0, 8), (0, 24, 32), (0, 72, 84)] && loadSym wJ4.S1.mem 0 24 8 == .reg .rax &&
    loadSym wJ4.S1.mem 0 72 4 == .un .trunc .W32 (.reg .r13) &&
    loadSym wJ4.S1.mem 0 76 4 == .un .trunc .W32 (.reg .r12) &&
    loadSym wJ4.S1.mem 0 80 4 == .un .trunc .W32 (.reg .r15) && wJ4.S1.reg .rdi == some (.reg .rbx) &&
    wJ4.S1.reg .rsi == some (.ptr 0 72) && wJ4.S1.reg .rdx == some (.lit 3) && wJ4.S1.reg .rcx == some (.ptr 0 528) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14].all fun q => wJ4.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ5_f0 : (wJ5.S0.reg .rsp == some (.ptr 0 8) && wJ5.S0.regions == [1752, 24] && writesWithin wJ5.S0 [] &&
    wJ5.S0.reg .rax == some (.ptr 0 532) && wJ5.S0.reg .rbx == some (.lit 4) &&
    wJ5.S0.reg .rbp == some (.un .trunc .W32 (.reg .r14)) && wJ5.S0.reg .r15 == some (.ptr 0 544) &&
    ([Reg64.r14].all fun q => wJ5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ5_f1 : (wJ5.S1.reg .rsp == some (.ptr 0 0) && wJ5.S1.regions == [1752, 24] &&
    writesWithin wJ5.S1 [(0, 0, 8)] && wJ5.S1.reg .rdi == some (.ptr 0 648) && wJ5.S1.reg .r12 == some (.ptr 0 648) &&
    wJ5.S1.reg .rsi == some (.load 0 16 8) && wJ5.S1.reg .rdx == some (.load 1 16 8) &&
    wJ5.S1.reg .rbx == some (.lit 4) && ([Reg64.r14].all fun q => wJ5.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ6_f1 : (wJ6.S1.reg .rsp == some (.ptr 0 0) && wJ6.S1.regions == [1752] &&
    writesWithin wJ6.S1 [(0, 0, 8), (0, 68, 72)] && loadSym wJ6.S1.mem 0 68 4 == .un .trunc .W32 (.reg .rdx) &&
    wJ6.S1.reg .rdi == some (.reg .r12) && wJ6.S1.reg .rsi == some (.load 0 24 8) &&
    wJ6.S1.reg .rdx == some (.lit 268435456) &&
    ([Reg64.rbx, .r14].all fun q => wJ6.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wJ7_f1 : (wJ7.S1.reg .rsp == some (.ptr 0 8) && wJ7.S1.regions == [1752] && writesWithin wJ7.S1 [] &&
    wJ7.S1.reg .rax == some (.ptr 0 532) && wJ7.S1.reg .rbp == some (.un .trunc .W32 (.reg .rdx)) &&
    wJ7.S1.reg .r15 == some (.ptr 0 544) &&
    ([Reg64.rbx, .r14].all fun q => wJ7.S1.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
