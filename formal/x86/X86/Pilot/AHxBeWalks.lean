module

public import X86.Pilot.AHxBdWalks

/-!
# `cpu::execute::apply_hint`, arm 10 (`BitDecomposeExp`): the walks

`w527` (`.L_52`) reads the hint's `bits`' tag and offset, `value`, `nbits` (region 1) and the `Mem`'s pages (region 2)
into the frame and calls `dlog_at(out = R 240 + 104, pages, len, g, fp, value, nbits, what)` 40 below the arm's RSP.
`w548`: `dlog_at`'s box returned (`.L_21`), else its `u128` (low at `out + 16`) copied to 72 and 64 and `bits_base`'s
arguments set, at the shared tail 564. Both on `R 240` (`AHxBd`'s layout).
-/

namespace X86.Pilot.AHxBe

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint X86.Pilot.AHxBd

@[expose] public section

def S527 : SState := init [248, 20, 24] [(.rsp, .ptr 0 40), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S548 : SState := init [248] [(.rsp, .ptr 0 8), (.r15, .ptr 0 104)]

sym_walk w527 := run code jumps [] 527 S527
sym_walk w548 := run code jumps [564] 548 S548

theorem w527_ok : (w527.S0.reg .rbx == some (.reg .rcx) && w527.S0.reg .rcx == some (.reg .rcx) &&
    w527.S0.reg .rdx == some (.load 2 16 8) && w527.S0.reg .rsi == some (.load 2 8 8) &&
    w527.S0.reg .rdi == some (.ptr 0 104) && w527.S0.reg .rsp == some (.ptr 0 0) &&
    w527.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w527.S0.reg .r9 == some (.load 1 4 4) &&
    w527.S0.reg .r14 == some (.reg .r14) && w527.S0.reg .r15 == some (.ptr 0 104) &&
    w527.S0.reg .rbp == some (.ptr 2 0) &&
    loadSym w527.S0.mem 0 0 8 == .retAddr && loadSym w527.S0.mem 0 8 8 == .load 1 8 4 &&
    loadSym w527.S0.mem 0 48 4 == .load 1 12 4 && loadSym w527.S0.mem 0 56 8 == .load 1 16 4 &&
    loadSym w527.S0.mem 0 88 8 == .load 1 8 4 &&
    writesWithin w527.S0 [(0, 0, 32), (0, 48, 64), (0, 88, 96)] && w527.S0.regions == [248, 20, 24] &&
    w527.S0.reg .r13 == some (.load 2 8 8) && w527.S0.reg .r12 == some (.load 2 16 8)) = true := by
  decide +kernel

theorem w548_ok : (w548.S0.reg .rax == some (.load 0 112 8) && w548.S0.reg .rsp == some (.ptr 0 248) &&
    popsOk w548.S0 0 pushes32 && writesWithin w548.S0 [] && w548.S0.regions == [248] &&
    w548.S1.reg .rdi == some (.ptr 0 104) && w548.S1.reg .rsp == some (.ptr 0 24) &&
    w548.S1.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w548.S1.reg .r9 == some (.load 0 48 4) &&
    w548.S1.reg .r15 == some (.ptr 0 104) && w548.S1.reg .rbp == some (.reg .rbp) &&
    loadSym w548.S1.mem 0 64 8 == .load 0 128 8 && loadSym w548.S1.mem 0 72 8 == .load 0 120 8 &&
    loadSym w548.S1.mem 0 56 8 == .load 0 56 8 && loadSym w548.S1.mem 0 88 8 == .load 0 88 8 &&
    writesWithin w548.S1 [(0, 24, 40), (0, 64, 80)] && w548.S1.regions == [248] &&
    w548.S1.reg .rsi == some (.reg .r13) && w548.S1.reg .rdx == some (.reg .r12) &&
    w548.S1.reg .rcx == some (.reg .rbx)) = true := by
  decide +kernel

end

end X86.Pilot.AHxBe
