module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of a turn's frees (directives 533, 546, 550)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wF1` from 533 (region 1 task
`i`'s slot at RBX - 8): to 539 (zero capacity, `S0`) or `free` of the task's vector (`S1`), one call a walk.
`wF2` from 546 (after the tasks' vector's `free`): `free` of the padding row (`S1`), or, its capacity zero, the
tables' loop's back edge (314) or past it (558), both `S0`; `wF3` from 550 (after that `free`): 314 or 558, both `S0`.
-/

namespace X86.Pilot.LayoutBuildFWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SF : SState := init [760] [(.rsp, .ptr 0 8)]
def SF1 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 8
sym_walk wF1 := run code jumps [539] 533 SF1
sym_walk wF2 := run code jumps [314, 558] 546 SF
sym_walk wF3 := run code jumps [314, 558] 550 SF

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wF1_ok : (csOk wF1.S1 && wF1.S1.reg .rdi == some (.load 1 8 8) && wF1.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym wF1.S1.mem 0 0 8 == .retAddr && writesWithin wF1.S1 [(0, 0, 8)] && wF1.S1.regions == [760, 16]) = true := by
  decide +kernel

theorem wF2_ok : (keeps wF2.S0 [.r13] && wF2.S0.reg .rax == some (.load 0 552 8) &&
    wF2.S0.reg .rdi == some (.lit 1) && wF2.S0.reg .rsp == some (.ptr 0 8) && wF2.S0.reg .r8 == some (.lit 15) &&
    wF2.S0.reg .r9 == some (.lit 40) && wF2.S0.mem == [] && wF2.S0.regions == [760] &&
    keeps wF2.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wF2.S1.reg .rdi == some (.load 0 408 8) &&
    wF2.S1.reg .rsp == some (.ptr 0 0) && loadSym wF2.S1.mem 0 0 8 == .retAddr &&
    writesWithin wF2.S1 [(0, 0, 8)] && wF2.S1.regions == [760]) = true := by
  decide +kernel

theorem wF3_ok : (keeps wF3.S0 [.r13] && wF3.S0.reg .rax == some (.load 0 552 8) &&
    wF3.S0.reg .rdi == some (.lit 1) && wF3.S0.reg .rsp == some (.ptr 0 8) && wF3.S0.reg .r8 == some (.lit 15) &&
    wF3.S0.reg .r9 == some (.lit 40) && wF3.S0.mem == [] && wF3.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildFWalks
