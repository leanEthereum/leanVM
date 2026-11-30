module

public import X86.Pilot.ApplyHintWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 14 (`Inverse`): the walks

`w23` (`.L_80`) reads the hint's `value` and `dst` (region 1, the hint) and the `Mem`'s pages (region 2, its header)
and calls `word_at` into the frame at 72. `w33`: its `Err` returned (the box at frame 80), the cut at the
`Fault::OutOfMemory` tail (695) when `fp + dst` passes `MAX_CELLS`, the zero word put (`jmp Mem::put` after the pops),
or `F128::inv` called on it. `w45`: the inverse put. Region 0 is the frame, RSP 8 into it.
-/

namespace X86.Pilot.AHxInv

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

def S23 : SState := init [216, 12, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S33 : SState := init [216] [(.rsp, .ptr 0 8), (.r14, .ptr 0 72)]
def S45 : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w23 := run code jumps [] 23 S23
sym_walk w33 := run code jumps [695] 33 S33
sym_walk w45 := run code jumps [] 45 S45

/-- `fp + dst`, the walks' term. -/
def c2S : Sym := .bin .add .W64 (.reg .rbx) (.un .trunc .W32 (.reg .r15))

theorem w23_ok : (w23.S0.reg .rbx == some (.load 1 8 4) && w23.S0.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w23.S0.reg .rdx == some (.load 2 16 8) && w23.S0.reg .rsi == some (.load 2 8 8) &&
    w23.S0.reg .rdi == some (.ptr 0 72) && w23.S0.reg .rsp == some (.ptr 0 0) &&
    w23.S0.reg .r8 == some (.load 1 4 4) && w23.S0.reg .r14 == some (.ptr 0 72) &&
    w23.S0.reg .r15 == some (.un .trunc .W32 (.reg .r14)) && w23.S0.reg .rbp == some (.ptr 2 0) &&
    w23.S0.reg .r12 == some (.reg .r12) && w23.S0.reg .r13 == some (.ptr 1 0) &&
    loadSym w23.S0.mem 0 0 8 == .retAddr && writesWithin w23.S0 [(0, 0, 8)] &&
    w23.S0.regions == [216, 12, 24]) = true := by
  decide +kernel

theorem w33_ok : (w33.S0.reg .rax == some (.load 0 80 8) && w33.S0.reg .rsp == some (.ptr 0 216) &&
    popsOk w33.S0 0 pushes && writesWithin w33.S0 [] && w33.S0.regions == [216] &&
    w33.S1.reg .rsp == some (.ptr 0 8) && writesWithin w33.S1 [] && w33.S1.regions == [216] &&
    w33.S2.reg .rdi == some (.reg .rbp) && w33.S2.reg .rsi == some (.un .trunc .W32 c2S) &&
    w33.S2.reg .rdx == some (.lit 0) && w33.S2.reg .rcx == some (.lit 0) &&
    w33.S2.reg .rsp == some (.ptr 0 208) && popsOk w33.S2 0 pushes && writesWithin w33.S2 [] &&
    w33.S2.regions == [216] &&
    w33.S3.reg .rdi == some (.load 0 80 8) && w33.S3.reg .rsi == some (.load 0 88 8) &&
    w33.S3.reg .rsp == some (.ptr 0 0) && w33.S3.reg .r14 == some c2S && w33.S3.reg .rbp == some (.reg .rbp) &&
    w33.S3.reg .rbx == some (.reg .rbx) && w33.S3.reg .r12 == some (.reg .r12) &&
    w33.S3.reg .r13 == some (.reg .r13) && w33.S3.reg .r15 == some (.reg .r15) &&
    loadSym w33.S3.mem 0 0 8 == .retAddr && writesWithin w33.S3 [(0, 0, 8)] && w33.S3.regions == [216]) = true := by
  decide +kernel

theorem w45_ok : (w45.S0.reg .rdi == some (.reg .rbp) && w45.S0.reg .rsi == some (.un .trunc .W32 (.reg .r14)) &&
    w45.S0.reg .rdx == some (.reg .rax) && w45.S0.reg .rcx == some (.reg .rdx) &&
    w45.S0.reg .rsp == some (.ptr 0 208) && popsOk w45.S0 0 pushes && writesWithin w45.S0 [] &&
    w45.S0.regions == [216]) = true := by
  decide +kernel

end

end X86.Pilot.AHxInv
