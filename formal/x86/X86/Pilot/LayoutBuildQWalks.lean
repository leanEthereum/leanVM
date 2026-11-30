module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of `q`'s allocation (block 7 to 13)

Region 0 is the stack as in `LayoutBuildWalks` (frame offset `o` at `o + 8`), region 1 the layout's first 112 bytes
(R13). `wQ` from block 7: `committed_len` (`qS`: `n_lanes` shifted by `mu + 58`, the shift's count from AL), its check
(`capC`, a trap), then block 13 for a zero length (the dangling 8) or `__rust_alloc(8 len, 8)`; `wR` from its return to
block 13 or to the null trap.
-/

namespace X86.Pilot.LayoutBuildQWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SQ : SState := init [760, 112] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
sym_walk wQ := run code jumps [68] 43 SQ
def SR : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wR := run code jumps [68] 60 SR

/-- AL after `movb 96(%r13), %al`, the shift's count after `addb $58`. -/
def alS : Sym := .bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 1 96 1))
def cntS : Sym := .bin .merge .W8 alS (.bin .add .W8 (.lit 58) alS)
/-- `committed_len`, its byte size, its top three bits. -/
def qS : Sym := .bin .shl .W64 (.load 1 104 8) cntS
def dS : Sym := .bin .mul .W64 qS (.lit 8)
def hiS : Sym := .bin .shr .W64 qS (.lit 61)
/-- The capacity check (`seta` against RBP, `setne` of the top bits, `orb`), the zero test. -/
def gtS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 dS (.reg .rbp))) (.not (.cmp .eq .W64 dS (.reg .rbp)))) (.lit 1) (.lit 0)
def orS : Sym :=
  .bin .or .W8 (.bin .merge .W8 (.reg .rcx) gtS)
    (.bin .merge .W8 hiS (.ite (.not (.cmp .eq .W64 hiS (.lit 0))) (.lit 1) (.lit 0)))
def capC : SBool := .not (.cmp .eq .W8 orS (.lit 0))
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 dS dS) (.lit 0)

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wQ_ok : (wQ.S1.reg .rbp == some (.lit 8) && wQ.S1.reg .r12 == some qS &&
    wQ.S1.reg .rsp == some (.ptr 0 8) && wQ.S1.reg .r13 == some (.ptr 1 0) && keeps wQ.S1 [.rbx, .r14, .r15] &&
    loadSym wQ.S1.mem 0 240 8 == .lit 0 && loadSym wQ.S1.mem 0 392 8 == .reg .rbx &&
    loadSym wQ.S1.mem 0 440 8 == .lit 0 && writesWithin wQ.S1 [(0, 240, 248), (0, 392, 400), (0, 440, 448)] &&
    wQ.S1.regions == [760, 112] &&
    wQ.S2.reg .rdi == some dS && wQ.S2.reg .rsi == some (.lit 8) && wQ.S2.reg .r12 == some qS &&
    wQ.S2.reg .rsp == some (.ptr 0 0) && wQ.S2.reg .r13 == some (.ptr 1 0) && keeps wQ.S2 [.rbx, .r14, .r15] &&
    loadSym wQ.S2.mem 0 392 8 == .reg .rbx && loadSym wQ.S2.mem 0 440 8 == .lit 0 &&
    writesWithin wQ.S2 [(0, 0, 8), (0, 392, 400), (0, 440, 448)] && wQ.S2.regions == [760, 112]) = true := by
  decide +kernel

theorem wR_ok : (wR.S0.reg .rbp == some (.reg .rax) && wR.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wR.S0 [.rbx, .r12, .r13, .r14, .r15] && loadSym wR.S0.mem 0 240 8 == .reg .r12 &&
    writesWithin wR.S0 [(0, 240, 248)] && wR.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildQWalks
