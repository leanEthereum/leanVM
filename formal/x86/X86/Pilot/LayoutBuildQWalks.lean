module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of `q`'s allocation (block 7 to 13)

Region 0 is the stack as in `LayoutBuildWalks` (frame offset `o` at `o + 8`), region 1 the layout's first 112 bytes
(R13). `wQ` from block 7: `committed_len` (`qS`: `n_lanes` shifted by `mu + 58`, the shift's count from AL), its check
(`capC`, a trap), then block 13 for a zero length (the dangling 8) or `__rust_alloc(8 len, 8)`; `wR` from its return to
block 13 or to the null trap.
-/

namespace X86.Pilot.LayoutBuildQWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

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

end

end X86.Pilot.LayoutBuildQWalks
