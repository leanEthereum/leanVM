module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm's walks

Region 0 is the frame from its return slot (`SF`). `wD1`: the arm (441), the mode byte's word at frame word 16, the
cell's bound check (734, a cut), `Mem::read(a1)` (back at 451). `wD9`: after the mode's write (851, `_127`), the three
cells at frame offset 64 (`a1` from frame word 416, `a2` from R12, `a3` from frame word 8), table 3 in RBX, then
`bump_access_counts` (back at 864, `XD`'s cut).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

sym_walk wD1 := run code jumps [734] 441 SF
sym_walk wD9 := run code jumps [] 851 SF

theorem wD1_f1 : (wD1.S1.reg .rsp == some (.ptr 0 0) && wD1.S1.regions == [1752] &&
    writesWithin wD1.S1 [(0, 0, 8), (0, 24, 32), (0, 56, 64)] && loadSym wD1.S1.mem 0 56 8 == .reg .r11 &&
    loadSym wD1.S1.mem 0 24 8 == .reg .r13 && wD1.S1.reg .rdi == some (.ptr 0 280) &&
    wD1.S1.reg .rsi == some (.un .trunc .W32 cA) && wD1.S1.reg .r15 == some cA &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14].all fun q => wD1.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wD9_f0 : (wD9.S0.reg .rsp == some (.ptr 0 0) && wD9.S0.regions == [1752] &&
    writesWithin wD9.S0 [(0, 0, 8), (0, 72, 84)] && loadSym wD9.S0.mem 0 72 4 == .un .trunc .W32 (.load 0 424 8) &&
    loadSym wD9.S0.mem 0 76 4 == .un .trunc .W32 (.reg .r12) &&
    loadSym wD9.S0.mem 0 80 4 == .un .trunc .W32 (.load 0 16 8) && wD9.S0.reg .rdi == some (.reg .rbp) &&
    wD9.S0.reg .rsi == some (.reg .r15) && wD9.S0.reg .rdx == some (.lit 3) &&
    wD9.S0.reg .rcx == some (.ptr 0 528) && wD9.S0.reg .rbx == some (.lit 3) &&
    ([Reg64.rbp, .r12, .r14, .r15].all fun q => wD9.S0.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
