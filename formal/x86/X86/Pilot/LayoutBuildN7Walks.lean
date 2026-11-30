module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walk to `run_blocks`' dispatch (directive 780)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wN0`: the `callq` at 780 alone.
-/

namespace X86.Pilot.LayoutBuildN7Walks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SN : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wN0 := run code jumps [] 780 SN

theorem wN0_ok : (wN0.S0.reg .rsp == some (.ptr 0 0) && loadSym wN0.S0.mem 0 0 8 == .retAddr &&
    writesWithin wN0.S0 [(0, 0, 8)] && wN0.S0.regions == [760] &&
    ([.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg64).all
      fun q => wN0.S0.reg q == some (.reg q)) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildN7Walks
