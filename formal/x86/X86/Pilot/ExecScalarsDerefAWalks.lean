module

public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.XmulXAt
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.XmulXAt
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm's address walks

Region 0 is the frame from its return slot (`SF`). `wD2` (451): the pointer's high half nonzero (1000, a cut) or
`GPow::log_below(&mut g, p, MAX_CELLS)` (back at 458). `wD3` (458): `a1` saved at frame word 416, `o2` in EDI; the
log undefined (466, `_64`, a cut, state 0), `b + o2` below `MAX_CELLS` (495, the mode's dispatch, a cut) or not
(466), both state 1.
`wD4` (466): `field::g_pow(o2)` (back at 468). `wD5` (468): the inline product of the pointer by the power, then
`log_below` of it (back at 492). `wD6` (492): the log undefined (1027, a cut) or the cell in R12 (495).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

sym_walk wD2 := run code jumps [1000] 451 SF
sym_walk wD3 := run code jumps [495, 466] 458 SF
sym_walk wD4 := run code jumps [] 466 SF
sym_walk wD5 := run code jumps [] 468 SF
sym_walk wD6 := run code jumps [1027, 495] 492 SF

theorem wD2_f1 : (wD2.S1.reg .rsp == some (.ptr 0 0) && wD2.S1.regions == [1752] &&
    writesWithin wD2.S1 [(0, 0, 8)] && wD2.S1.reg .rdi == some (.ptr 0 648) &&
    wD2.S1.reg .rsi == some (.reg .rax) && wD2.S1.reg .rdx == some (.lit 268435456) &&
    wD2.S1.reg .r13 == some (.reg .rax) &&
    ([Reg64.rbx, .rbp, .r12, .r14, .r15].all fun q => wD2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The sum `o2 + b`. -/
def sD : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .r12)) (.un .trunc .W32 (.reg .rdx))

theorem wD3_f0 : (wD3.S0.reg .rsp == some (.ptr 0 8) && wD3.S0.regions == [1752] &&
    writesWithin wD3.S0 [(0, 424, 432)] && loadSym wD3.S0.mem 0 424 8 == .reg .r15 &&
    wD3.S0.reg .rdi == some (.un .trunc .W32 (.reg .r12)) &&
    ([Reg64.rbx, .rbp, .r13, .r14, .r15].all fun q => wD3.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wD3_f1 : (wD3.S1.reg .rsp == some (.ptr 0 8) && wD3.S1.regions == [1752] &&
    writesWithin wD3.S1 [(0, 424, 432)] && loadSym wD3.S1.mem 0 424 8 == .reg .r15 && wD3.S1.reg .r12 == some sD &&
    wD3.S1.reg .rdi == some (.un .trunc .W32 (.reg .r12)) &&
    ([Reg64.rbx, .rbp, .r13, .r14, .r15].all fun q => wD3.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wD4_f0 : (wD4.S0.reg .rsp == some (.ptr 0 0) && wD4.S0.regions == [1752] &&
    writesWithin wD4.S0 [(0, 0, 8)] &&
    ([Reg64.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wD4.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wD5_f0 : (wD5.S0.reg .rsp == some (.ptr 0 0) && wD5.S0.regions == [1752] &&
    writesWithin wD5.S0 [(0, 0, 8)] && wD5.S0.reg .rdi == some (.ptr 0 648) &&
    wD5.S0.reg .rsi == some (XmulXAt.redT (.reg .r13) (.reg .rax)) && wD5.S0.reg .rdx == some (.lit 268435456) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wD5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wD6_f1 : (wD6.S1.reg .rsp == some (.ptr 0 8) && wD6.S1.regions == [1752] && writesWithin wD6.S1 [] &&
    wD6.S1.reg .r12 == some (.un .trunc .W32 (.reg .rdx)) &&
    ([Reg64.rbx, .rbp, .r13, .r14, .r15].all fun q => wD6.S1.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
