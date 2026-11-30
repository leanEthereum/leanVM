module

public import X86.Pilot.AHxBdWalks

/-!
# `cpu::execute::apply_hint`, arm 5 (`CellAddress`): the walks

`w441` (`.L_25`) reads the hint (region 1: `ptr` 4, `cell` 8) and the powers' length (region 2, the `GPow` at RCX):
the `Fault::OutOfMemory` tail at 695 when `fp + cell` passes `MAX_CELLS`; the point 457 when the power is there; else
`GPow::extend(g, fp + cell)`, `fp` kept in RBX, `g` in R14. `w454`: back from `extend`, `ud2` unless the power is there
now, else 457. `w457`: the tail at 695 when `fp + ptr` passes `MAX_CELLS`, else the point 462 with the powers' pointer
in RAX. `w462` (the power at `RAX + 8 R15`, region 1 by an alias): the tail jump to `put(m, fp + ptr, (g^cell, 0))`.
-/

namespace X86.Pilot.AHxCa

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint X86.Pilot.AHxBd

@[expose] public section

def S441 : SState := init [216, 12, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rcx, .ptr 2 0)]
def S454 : SState := init [216, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def S457 : SState := init [216, 24] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]
/-- The power's address, `RAX + 8 R15`. -/
def pS : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r15) (.lit 8))
def S462 : SState := (init [216, 8] [(.rsp, .ptr 0 8)]).withAlias pS 1 0

sym_walk w441 := run code jumps [457, 695] 441 S441
sym_walk w454 := run code jumps [457] 454 S454
sym_walk w457 := run code jumps [695, 462] 457 S457
sym_walk w462 := run code jumps [] 462 S462

/-- The cell, `fp + cell`. -/
def c1S : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .r14)) (.load 1 8 4)

theorem w441_ok : (w441.S0.reg .rsp == some (.ptr 0 8) && writesWithin w441.S0 [] &&
    w441.S0.regions == [216, 12, 24] &&
    w441.S1.reg .rbx == some (.un .trunc .W32 (.reg .r14)) && w441.S1.reg .rcx == some (.ptr 2 0) &&
    w441.S1.reg .rsp == some (.ptr 0 8) && w441.S1.reg .r12 == some (.load 1 4 4) &&
    w441.S1.reg .r15 == some c1S && w441.S1.reg .rbp == some (.reg .rbp) && writesWithin w441.S1 [] &&
    w441.S1.regions == [216, 12, 24] &&
    w441.S2.reg .rbx == some (.un .trunc .W32 (.reg .r14)) && w441.S2.reg .rsi == some c1S &&
    w441.S2.reg .rdi == some (.ptr 2 0) && w441.S2.reg .rsp == some (.ptr 0 0) &&
    w441.S2.reg .r12 == some (.load 1 4 4) && w441.S2.reg .r14 == some (.ptr 2 0) &&
    w441.S2.reg .r15 == some c1S && w441.S2.reg .rbp == some (.reg .rbp) &&
    loadSym w441.S2.mem 0 0 8 == .retAddr && writesWithin w441.S2 [(0, 0, 8)] &&
    w441.S2.regions == [216, 12, 24]) = true := by
  decide +kernel

theorem w454_ok : (w454.S0.reg .rcx == some (.ptr 1 0) && w454.S0.reg .rsp == some (.ptr 0 8) &&
    w454.S0.reg .rbx == some (.reg .rbx) && w454.S0.reg .r12 == some (.reg .r12) &&
    w454.S0.reg .r15 == some (.reg .r15) && w454.S0.reg .rbp == some (.reg .rbp) && writesWithin w454.S0 [] &&
    w454.S0.regions == [216, 24]) = true := by
  decide +kernel

theorem w457_ok : (w457.S0.reg .rsp == some (.ptr 0 8) && writesWithin w457.S0 [] && w457.S0.regions == [216, 24] &&
    w457.S1.reg .rax == some (.load 1 8 8) && w457.S1.reg .rsp == some (.ptr 0 8) &&
    w457.S1.reg .r12 == some (.bin .add .W64 (.reg .rbx) (.reg .r12)) && w457.S1.reg .rbp == some (.reg .rbp) &&
    w457.S1.reg .r15 == some (.reg .r15) && writesWithin w457.S1 [] && w457.S1.regions == [216, 24]) = true := by
  decide +kernel

theorem w462_ok : (w462.S0.reg .rdi == some (.reg .rbp) && w462.S0.reg .rsi == some (.un .trunc .W32 (.reg .r12)) &&
    w462.S0.reg .rdx == some (.load 1 0 8) && w462.S0.reg .rcx == some (.lit 0) &&
    w462.S0.reg .rsp == some (.ptr 0 208) && popsOk w462.S0 0 pushes && writesWithin w462.S0 [] &&
    w462.S0.regions == [216, 8]) = true := by
  decide +kernel

end

end X86.Pilot.AHxCa
