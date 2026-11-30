module

public import X86.Pilot.ApplyHintWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 7 (`WitnessHeap`): the walks

`w352` (`.L_35`) reads the hint's `ptr`, `lo` (into the frame at 72) and `len` (region 1) and the `Mem`'s pages
(region 2), pushes `what` and calls `log_at` with its result at 88. `w365`: `log_at`'s box returned (`.L_21`), the
`Fault::OutOfMemory` tail (695) when `K + lo + len` passes `MAX_CELLS`, else the pops and the tail jump to
`put_witness` (`.L_34`). Region 0 is `R 224`, 16 bytes below the arm's frame for the two pushes (the frame's words
16 further).
-/

namespace X86.Pilot.AHxWh

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

/-- The pops of the exit on region `R 224`. -/
def pushes16 : List (Reg64 × Nat) :=
  [(.rbx, 176), (.r12, 184), (.r13, 192), (.r14, 200), (.r15, 208), (.rbp, 216)]

def S352 : SState := init [232, 40, 24] [(.rsp, .ptr 0 24), (.r13, .ptr 1 0), (.rbp, .ptr 2 0)]
def S365 : SState := init [232, 40] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.r15, .ptr 0 88)]

sym_walk w352 := run code jumps [] 352 S352
sym_walk w365 := run code jumps [695] 365 S365

theorem w352_ok : (w352.S0.reg .rbx == some (.load 1 12 4) && w352.S0.reg .rcx == some (.reg .rcx) &&
    w352.S0.reg .rdx == some (.load 2 16 8) && w352.S0.reg .rsi == some (.load 2 8 8) &&
    w352.S0.reg .rdi == some (.ptr 0 88) && w352.S0.reg .rsp == some (.ptr 0 0) &&
    w352.S0.reg .r8 == some (.un .trunc .W32 (.reg .r14)) && w352.S0.reg .r9 == some (.load 1 4 4) &&
    w352.S0.reg .r12 == some (.reg .r12) && w352.S0.reg .r14 == some (.reg .r14) &&
    w352.S0.reg .r15 == some (.ptr 0 88) && w352.S0.reg .rbp == some (.ptr 2 0) &&
    w352.S0.reg .r13 == some (.ptr 1 0) &&
    loadSym w352.S0.mem 0 0 8 == .retAddr && loadSym w352.S0.mem 0 72 8 == .load 1 8 4 &&
    writesWithin w352.S0 [(0, 0, 24), (0, 72, 80)] && w352.S0.regions == [232, 40, 24]) = true := by
  decide +kernel

theorem w365_ok : (w365.S0.reg .rax == some (.load 0 96 8) && w365.S0.reg .rsp == some (.ptr 0 232) &&
    popsOk w365.S0 0 pushes16 && writesWithin w365.S0 [] && w365.S0.regions == [232, 40] &&
    w365.S1.reg .rsp == some (.ptr 0 24) && writesWithin w365.S1 [] && w365.S1.regions == [232, 40] &&
    w365.S2.reg .rcx == some (.load 1 32 8) && w365.S2.reg .rdx == some (.load 1 24 8) &&
    w365.S2.reg .rsi == some (.reg .r12) && w365.S2.reg .rdi == some (.reg .rbp) &&
    w365.S2.reg .rsp == some (.ptr 0 224) &&
    w365.S2.reg .r8 == some (.bin .add .W64 (.load 0 72 8) (.load 0 92 4)) &&
    w365.S2.reg .r9 == some (.un .trunc .W32 (.reg .rbx)) && popsOk w365.S2 0 pushes16 &&
    writesWithin w365.S2 [] && w365.S2.regions == [232, 40]) = true := by
  decide +kernel

end

end X86.Pilot.AHxWh
