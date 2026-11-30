module

public import X86.Pilot.AHxArWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 1 (`AllocFrames`): the walks

`w379` (`.L_12`): `ptr`, `size` and `start_inverse` (the hint, region 1) to the frame, `tail` to R13, then
`k_word_at(pages, len, fp, end, what)` (the `Mem`'s pages, region 2). Its region 0 is `R 216` (RSP 16 into it, its base
16-byte aligned for the `vmovdqa` of `start_inverse`). `w395`: `k_word_at`'s `Err` returned, or the span
`x * start_inverse` (`spS`: `vpclmulqdq` and the reduction) zero (the cut at 665, `.L_15`), or `log_below(g, span,
MAX_CELLS)`. `w423`: not found (665), `size * n + tail` overflowing (`ovS`, the cut at 695), or the cut at 343. Their
region 0 is `R 208`, RSP 8 into it.
-/

namespace X86.Pilot.AHxAf

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint
open X86.Pilot.AHxAr (keeps)

@[expose] public section

/-- The carry-less product of the word and `start_inverse`'s low word, its high and low halves. -/
def clS : VSym := .bin (.clmul 0) .W128 (.lanes4 (.reg .rdx) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.load 0 56 8) (.load 0 64 8) (.lit 0) (.lit 0))
def hiS : Sym := .vlane clS 1
def loS : Sym := .vlane clS 0
/-- The reduction's fold of the high half. -/
def tS : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hiS (.lit 60)) hiS)
  (.bin .xor .W64 (.bin .shr .W64 hiS (.lit 61)) (.bin .shr .W64 hiS (.lit 63)))
/-- The span. -/
def spS : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 tS (.lit 4))
  (.bin .mul .W64 tS (.lit 8))) (.bin .xor .W64 (.bin .add .W64 tS tS) loS)) tS

/-- `size * n` and the flags of `mull`, `addl` as `seto`, `setb`, `orb` leave them in DL. -/
def prS : Sym := .bin .mul .W32 (.load 0 24 4) (.reg .rdx)
def cS : Sym := .ite (.cmp .addC .W32 (.reg .r13) prS) (.lit 1) (.lit 0)
def dS : Sym := .bin .merge .W8 (.bin .mulhi .W32 (.load 0 24 4) (.reg .rdx)) cS
def fS : Sym := .bin .merge .W8 (.reg .rcx) (.ite (.cmp .mulC .W32 (.load 0 24 4) (.reg .rdx)) (.lit 1) (.lit 0))
/-- The overflow test. -/
def ovS : SBool := .cmp .eq .W8 (.bin .merge .W8 dS (.bin .or .W8 dS fS)) (.lit 1)

def S379 : SState := (init [224, 40, 24] [(.rsp, .ptr 0 16), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]).withAlign 0 4
def S395 : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w379 := run code jumps [] 379 S379
sym_walk w395 := run code jumps [665] 395 S395
sym_walk w423 := run code jumps [665, 695, 343] 423 S395

theorem w379_ok : (w379.S0.reg .rbx == some (.reg .rcx) && w379.S0.reg .rcx == some (.load 1 12 4) &&
    w379.S0.reg .rdx == some (.un .trunc .W32 (.reg .r14)) && w379.S0.reg .rsi == some (.load 2 16 8) &&
    w379.S0.reg .rdi == some (.load 2 8 8) && w379.S0.reg .rsp == some (.ptr 0 8) &&
    w379.S0.reg .rbp == some (.ptr 2 0) && w379.S0.reg .r13 == some (.load 1 16 4) && keeps w379.S0 [.r12, .r14] &&
    loadSym w379.S0.mem 0 8 8 == .retAddr && loadSym w379.S0.mem 0 24 4 == .load 1 4 4 &&
    loadSym w379.S0.mem 0 32 4 == .load 1 8 4 && loadSym w379.S0.mem 0 64 8 == .load 1 24 8 &&
    loadSym w379.S0.mem 0 72 8 == .load 1 32 8 &&
    writesWithin w379.S0 [(0, 8, 16), (0, 24, 28), (0, 32, 36), (0, 64, 80)] &&
    w379.S0.regions == [224, 40, 24]) = true := by
  decide +kernel

theorem w395_ok : (w395.S0.reg .rax == some (.reg .rdx) && w395.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w395.S0 0 pushes && writesWithin w395.S0 [] && w395.S0.regions == [216] &&
    w395.S1.reg .rsp == some (.ptr 0 8) && w395.S1.reg .r15 == some spS && writesWithin w395.S1 [] &&
    w395.S1.regions == [216] &&
    w395.S2.reg .rdx == some (.lit 268435456) && w395.S2.reg .rsi == some spS &&
    w395.S2.reg .rdi == some (.reg .rbx) && w395.S2.reg .rsp == some (.ptr 0 0) &&
    w395.S2.reg .r15 == some spS && keeps w395.S2 [.rbx, .rbp, .r12, .r13, .r14] &&
    loadSym w395.S2.mem 0 0 8 == .retAddr && writesWithin w395.S2 [(0, 0, 8)] &&
    w395.S2.regions == [216]) = true := by
  decide +kernel

theorem w423_ok : (w423.S0.reg .rsp == some (.ptr 0 8) && writesWithin w423.S0 [] && w423.S0.regions == [216] &&
    keeps w423.S0 [.r15] &&
    w423.S1.reg .rsp == some (.ptr 0 8) && writesWithin w423.S1 [] && w423.S1.regions == [216] &&
    w423.S2.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w423.S2.reg .rdx == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w423.S2.reg .rsi == some (.reg .rbx) &&
    w423.S2.reg .rdi == some (.reg .rbp) && w423.S2.reg .rsp == some (.ptr 0 8) &&
    w423.S2.reg .r8 == some (.load 0 16 4) && w423.S2.reg .r9 == some (.bin .add .W32 (.reg .r13) prS) &&
    writesWithin w423.S2 [] && w423.S2.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxAf
