module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `DEREF` mode's walks

Region 0 is the frame from its return slot (`SF`). `wM0` (495): `a3 = fp + o3` at frame word 8, R15 the cells'
slots; `OutOfMemory` (1004), the mode 2 (770, state 1), not 1 (784, state 2) or 1 (507, state 2), all cuts. `Pc`:
`wP1` (507) `GPow::note(&mut g, pc + 2)` (back at 511), `wP2` (511, the power a region at `pow + 8 pc`): the bound
(227, a cut) or `Mem::put(a2, (g^(pc + 2), 0))` (back at 849). `Fp`: `wF1` (770) `note(&mut g, fp)` (back at 774),
`wF2` (774, the power a region at `pow + 8 fp`) likewise. `Cell`: `wC1` (784) `Mem::cell(a2)` (back at 791), `wC2`
(791) its state not written (829, a cut) or `cell(a2)` again (back at 798), `wC3` (798) `put(a3, a2's word)`; `wC4`
(829) `cell(a3)` (back at 836), `wC5` (836) not written (the link, 927, a cut) or `cell(a3)` again (back at 843),
`wC6` (843) `put(a2, a3's word)`. `wQ` (849): `put`'s error (742, a cut) or 851.
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The frame and `pow[pc .. pc + 3]`. -/
def SP2 : SState := (init [1752, 24] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.load 0 656 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0

/-- The frame and `pow[fp]`. -/
def SF2 : SState := (init [1752, 8] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.load 0 656 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 1 0

sym_walk wM0 := run code jumps [1004, 770, 784, 507] 495 SF
sym_walk wP1 := run code jumps [] 507 SF
sym_walk wP2 := run code jumps [227] 511 SP2
sym_walk wF1 := run code jumps [] 770 SF
sym_walk wF2 := run code jumps [227] 774 SF2
sym_walk wC1 := run code jumps [] 784 SF
sym_walk wC2 := run code jumps [829] 791 SF
sym_walk wC3 := run code jumps [] 798 SF
sym_walk wC4 := run code jumps [] 829 SF
sym_walk wC5 := run code jumps [927] 836 SF
sym_walk wC6 := run code jumps [] 843 SF
sym_walk wQ := run code jumps [742, 851] 849 SF

theorem wM0_f1 : (wM0.S1.reg .rsp == some (.ptr 0 8) && wM0.S1.regions == [1752] &&
    writesWithin wM0.S1 [(0, 16, 24)] && loadSym wM0.S1.mem 0 16 8 == cC && wM0.S1.reg .r15 == some (.ptr 0 72) &&
    ([Reg64.rbx, .rbp, .r12, .r14].all fun q => wM0.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wM0_f2 : (wM0.S2.reg .rsp == some (.ptr 0 8) && wM0.S2.regions == [1752] &&
    writesWithin wM0.S2 [(0, 16, 24)] && loadSym wM0.S2.mem 0 16 8 == cC && wM0.S2.reg .r15 == some (.ptr 0 72) &&
    ([Reg64.rbx, .rbp, .r12, .r14].all fun q => wM0.S2.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wP1_f0 : (wP1.S0.reg .rsp == some (.ptr 0 0) && wP1.S0.regions == [1752] &&
    writesWithin wP1.S0 [(0, 0, 8)] && wP1.S0.reg .rdi == some (.ptr 0 648) &&
    wP1.S0.reg .rsi == some (.bin .add .W64 (.reg .rbx) (.lit 2)) &&
    wP1.S0.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.lit 2)) &&
    ([Reg64.rbx, .rbp, .r12, .r14, .r15].all fun q => wP1.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wP2_f1 : (wP2.S1.reg .rsp == some (.ptr 0 0) && wP2.S1.regions == [1752, 24] &&
    writesWithin wP2.S1 [(0, 0, 8)] && wP2.S1.reg .rdi == some (.ptr 0 280) && wP2.S1.reg .rbp == some (.ptr 0 280) &&
    wP2.S1.reg .rsi == some (.un .trunc .W32 (.reg .r12)) && wP2.S1.reg .rdx == some (.load 1 16 8) &&
    wP2.S1.reg .rcx == some (.lit 0) &&
    ([Reg64.rbx, .r12, .r13, .r14, .r15].all fun q => wP2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wF1_f0 : (wF1.S0.reg .rsp == some (.ptr 0 0) && wF1.S0.regions == [1752] &&
    writesWithin wF1.S0 [(0, 0, 8)] && wF1.S0.reg .rdi == some (.ptr 0 648) && wF1.S0.reg .rsi == some (.reg .rbp) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wF1.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wF2_f1 : (wF2.S1.reg .rsp == some (.ptr 0 0) && wF2.S1.regions == [1752, 8] &&
    writesWithin wF2.S1 [(0, 0, 8)] && wF2.S1.reg .rdi == some (.ptr 0 280) && wF2.S1.reg .rbp == some (.ptr 0 280) &&
    wF2.S1.reg .rsi == some (.un .trunc .W32 (.reg .r12)) && wF2.S1.reg .rdx == some (.load 1 0 8) &&
    wF2.S1.reg .rcx == some (.lit 0) &&
    ([Reg64.rbx, .r12, .r13, .r14, .r15].all fun q => wF2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC1_f0 : (wC1.S0.reg .rsp == some (.ptr 0 0) && wC1.S0.regions == [1752] &&
    writesWithin wC1.S0 [(0, 0, 8)] && wC1.S0.reg .rdi == some (.reg .r15) &&
    wC1.S0.reg .rsi == some (.load 0 288 8) && wC1.S0.reg .rdx == some (.load 0 296 8) &&
    wC1.S0.reg .rcx == some (.un .trunc .W32 (.reg .r12)) && wC1.S0.reg .rbp == some (.ptr 0 280) &&
    ([Reg64.rbx, .r12, .r13, .r14, .r15].all fun q => wC1.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC2_f0 : (wC2.S0.reg .rsp == some (.ptr 0 8) && wC2.S0.regions == [1752] && writesWithin wC2.S0 [] &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC2.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC2_f1 : (wC2.S1.reg .rsp == some (.ptr 0 0) && wC2.S1.regions == [1752] &&
    writesWithin wC2.S1 [(0, 0, 8)] && wC2.S1.reg .rdi == some (.reg .r15) &&
    wC2.S1.reg .rsi == some (.load 0 288 8) && wC2.S1.reg .rdx == some (.load 0 296 8) &&
    wC2.S1.reg .rcx == some (.un .trunc .W32 (.reg .r12)) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC2.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC3_f0 : (wC3.S0.reg .rsp == some (.ptr 0 0) && wC3.S0.regions == [1752] &&
    writesWithin wC3.S0 [(0, 0, 8)] && wC3.S0.reg .rdi == some (.reg .rbp) &&
    wC3.S0.reg .rsi == some (.load 0 16 8) && wC3.S0.reg .rdx == some (.load 0 72 8) &&
    wC3.S0.reg .rcx == some (.load 0 80 8) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC3.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC4_f0 : (wC4.S0.reg .rsp == some (.ptr 0 0) && wC4.S0.regions == [1752] &&
    writesWithin wC4.S0 [(0, 0, 8)] && wC4.S0.reg .rdi == some (.reg .r15) &&
    wC4.S0.reg .rsi == some (.load 0 288 8) && wC4.S0.reg .rdx == some (.load 0 296 8) &&
    wC4.S0.reg .rcx == some (.un .trunc .W32 (.load 0 16 8)) && wC4.S0.reg .rbx == some (.load 0 16 8) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun q => wC4.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC5_f0 : (wC5.S0.reg .rsp == some (.ptr 0 8) && wC5.S0.regions == [1752] && writesWithin wC5.S0 [] &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC5.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC5_f1 : (wC5.S1.reg .rsp == some (.ptr 0 0) && wC5.S1.regions == [1752] &&
    writesWithin wC5.S1 [(0, 0, 8)] && wC5.S1.reg .rdi == some (.reg .r15) &&
    wC5.S1.reg .rsi == some (.load 0 288 8) && wC5.S1.reg .rdx == some (.load 0 296 8) &&
    wC5.S1.reg .rcx == some (.un .trunc .W32 (.reg .rbx)) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC5.S1.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wC6_f0 : (wC6.S0.reg .rsp == some (.ptr 0 0) && wC6.S0.regions == [1752] &&
    writesWithin wC6.S0 [(0, 0, 8)] && wC6.S0.reg .rdi == some (.reg .rbp) &&
    wC6.S0.reg .rsi == some (.un .trunc .W32 (.reg .r12)) && wC6.S0.reg .rdx == some (.load 0 72 8) &&
    wC6.S0.reg .rcx == some (.load 0 80 8) &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wC6.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wQ_f0 : (wQ.S0.reg .rsp == some (.ptr 0 8) && wQ.S0.regions == [1752] && writesWithin wQ.S0 [] &&
    ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q => wQ.S0.reg q == some (.reg q))) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsXor
