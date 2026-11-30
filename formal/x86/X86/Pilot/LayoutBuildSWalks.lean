module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of the shared columns' start (directive 558)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wS0` from 558: `nrows` zero, on
to 562 (`S0`), else `free` of the outputs (`S1`).
-/

namespace X86.Pilot.LayoutBuildSWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SS : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wS0 := run code jumps [562] 558 SS

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wS0_ok : (keeps wS0.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && wS0.S0.reg .rsp == some (.ptr 0 8) && wS0.S0.mem == [] && wS0.S0.regions == [760] &&
    csOk wS0.S1 && wS0.S1.reg .rdi == some (.load 0 48 8) && wS0.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wS0.S1.mem 0 0 8 == .retAddr && writesWithin wS0.S1 [(0, 0, 8)] && wS0.S1.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildSWalks
