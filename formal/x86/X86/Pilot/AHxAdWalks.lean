module

public import X86.Pilot.AHxWhWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 3 (`AllocDyn`): the walks

`w321` (`.L_20`) reads the hint's `ptr` (kept in R15) and `size` (region 1) and the `Mem`'s pages (region 2), pushes
`what` and calls `log_at` with its result at 88. `w333`: `log_at`'s box returned (`.L_21`), or `size`'s cell count `K`
read and the cut at 343 (`.L_19`, the tail jump to `alloc`). Region 0 is `R 224`, as in arm 7.
-/

namespace X86.Pilot.AHxAd

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

def S321 : SState := init [232, 12, 24] [(.rsp, .ptr 0 24), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S333 : SState := init [232] [(.rsp, .ptr 0 8), (.r13, .ptr 0 88)]

sym_walk w321 := run code jumps [] 321 S321
sym_walk w333 := run code jumps [343] 333 S333

theorem w321_ok : (w321.S0.reg .rbx == some (.reg .rcx) && w321.S0.reg .rcx == some (.reg .rcx) &&
    w321.S0.reg .rdx == some (.load 2 16 8) && w321.S0.reg .rsi == some (.load 2 8 8) &&
    w321.S0.reg .rdi == some (.ptr 0 88) && w321.S0.reg .rsp == some (.ptr 0 0) &&
    w321.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w321.S0.reg .r9 == some (.load 1 8 4) &&
    w321.S0.reg .r12 == some (.reg .r12) && w321.S0.reg .r14 == some (.reg .r14) &&
    w321.S0.reg .r15 == some (.load 1 4 4) && w321.S0.reg .rbp == some (.ptr 2 0) &&
    w321.S0.reg .r13 == some (.ptr 0 88) && loadSym w321.S0.mem 0 0 8 == .retAddr &&
    writesWithin w321.S0 [(0, 0, 24)] && w321.S0.regions == [232, 12, 24]) = true := by
  decide +kernel

theorem w333_ok : (w333.S0.reg .rax == some (.load 0 96 8) && w333.S0.reg .rsp == some (.ptr 0 232) &&
    popsOk w333.S0 0 AHxWh.pushes16 && writesWithin w333.S0 [] && w333.S0.regions == [232] &&
    w333.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w333.S1.reg .rdx == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w333.S1.reg .rsi == some (.reg .rbx) && w333.S1.reg .rdi == some (.reg .rbp) &&
    w333.S1.reg .rsp == some (.ptr 0 24) && w333.S1.reg .r8 == some (.un .trunc .W32 (.reg .r15)) &&
    w333.S1.reg .r9 == some (.load 0 92 4) && writesWithin w333.S1 [] && w333.S1.regions == [232]) = true := by
  decide +kernel

end

end X86.Pilot.AHxAd
