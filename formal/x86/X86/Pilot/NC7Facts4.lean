module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s column stores, each word's write decided

The walks from 150 (committed) and 216 (rows) again, as `NC7Facts1`'s `yK92` and `NC7Facts2`'s `yR14`, their writes
the 64 words of the column (`col64`), one range each.
-/

namespace X86.Pilot.NC7Facts4

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

/-- The column's 64 words, 64 bytes apart, in region 1. -/
def col64 : List (Nat × Nat × Nat) := (List.range 64).map fun i => (1, 64 * i, 64 * i + 8)

sym_walk zK92 := run code jumps [111, 121, 238] 150 (SCol .r13)
sym_walk zR14 := run code jumps [183, 190, 238] 216 (SCol .rbx)

/-- leaf 0: at 121. -/
theorem zK92_0 : (zK92.S0.reg .rax == some (.lit 512) &&
    zK92.S0.reg .rbx == some (.bin .add .W64 (.lit 64) (.reg .rbx)) && zK92.S0.reg .rcx == some (.load 0 688 8) &&
    zK92.S0.reg .rdi == some (.load 0 24 8) && zK92.S0.reg .rbp == some (.bin .add .W64 (.lit 64) (.reg .rbp)) &&
    zK92.S0.reg .rsp == some (.ptr 0 8) && zK92.S0.reg .r9 == some (.load 0 32 8) &&
    zK92.S0.reg .r13 == some (.bin .add .W64 (.lit 8) (.reg .r13)) &&
    zK92.S0.reg .r15 == some (.bin .add .W64 (.lit 512) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .r8, .r10, .r11, .r12, .r14].all (fun q => zK92.S0.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym zK92.S0.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin zK92.S0 col64 && zK92.S0.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 1: at 111; leaf 2: at 238. -/
theorem zK92_1 : (zK92.S1.reg .rax == some (.bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 8)) (.load 0 80 8)) &&
    zK92.S1.reg .rbx == some (.bin .add .W64 (.reg .r14) (.load 0 64 8)) && zK92.S1.reg .rcx == some (.load 0 88 8) &&
    zK92.S1.reg .rdi == some (.load 0 24 8) && zK92.S1.reg .rbp == some (.bin .add .W64 (.lit 64) (.reg .rbp)) &&
    zK92.S1.reg .rsp == some (.ptr 0 8) && zK92.S1.reg .r9 == some (.load 0 32 8) &&
    zK92.S1.reg .r13 == some (.bin .add .W64 (.lit 4096) (.load 0 96 8)) &&
    zK92.S1.reg .r15 == some (.bin .add .W64 (.lit 512) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .r8, .r10, .r11, .r12, .r14].all (fun q => zK92.S1.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym zK92.S1.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin zK92.S1 col64 && zK92.S1.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 0: at 190. -/
theorem zR14_0 : (zR14.S0.reg .rax == some (.lit 512) &&
    zR14.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && zR14.S0.reg .rcx == some (.load 0 688 8) &&
    zR14.S0.reg .rdi == some (.reg .rbp) && zR14.S0.reg .rsp == some (.ptr 0 8) &&
    zR14.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    zR14.S0.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) &&
    zR14.S0.reg .r15 == some (.bin .add .W64 (.lit 12800) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11].all (fun q => zR14.S0.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => zR14.S0.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym zR14.S0.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin zR14.S0 col64 && zR14.S0.regions == [41720, 4040]) = true := by
  decide +kernel

/-- leaf 1: at 183; leaf 2: at 238. -/
theorem zR14_1 : (zR14.S1.reg .rax == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) &&
    zR14.S1.reg .rbx == some (.bin .add .W64 (.lit 4096) (.load 0 32 8)) && zR14.S1.reg .rcx == some (.load 0 688 8) &&
    zR14.S1.reg .rdi == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && zR14.S1.reg .rsp == some (.ptr 0 8) &&
    zR14.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    zR14.S1.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) &&
    zR14.S1.reg .r15 == some (.bin .add .W64 (.lit 12800) (.reg .r15)) &&
    [Reg64.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11].all (fun q => zR14.S1.reg q == some (.reg q)) &&
    [Reg64.r14].all (fun q => zR14.S1.reg q == some (.reg q)) &&
    (List.range 64).all (fun i => loadSym zR14.S1.mem 1 (0 + 64 * i) 8 == .load 0 (184 + 8 * i) 8) &&
    writesWithin zR14.S1 col64 && zR14.S1.regions == [41720, 4040]) = true := by
  decide +kernel

end

end X86.Pilot.NC7Facts4
