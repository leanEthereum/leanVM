module

public import X86.Pilot.ConstraintsProveWalksA
public meta import X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the setup's walks from 86, cut at 808 and 812

`w86` reaches two calls to `free` with different return addresses (the `eq` table's, back at 812, and the tables',
back at 833, the latter infeasible), so no single environment serves it. With 808 and 812 also cut, `w86s` reaches no
call: its leaves are 808 (no airs: the result written), 766 and 102 (`w86`'s, the same states); `w808` from 808 reaches
the `eq` table's `free` (back at 812) or 812.
-/

namespace X86.Pilot.ConstraintsProveWalksS

open X86.Sym X86.Code.F.Constraints_prove X86.Pilot.ConstraintsProveWalksA

@[expose] public section

/-- Walk `w808` from directive 808, `cmpq $0, 472(%rsp)`. -/
def S808 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w86s := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 808, 812, 819,
  834] 86 S86
sym_walk w808 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 808, 812, 819,
  834] 808 S808

theorem w86s_ok1 : (keeps w86s.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w86s.S1.reg .rax == some (.lit 0) && w86s.S1.reg .rbx == some (.load 0 624 8) &&
    w86s.S1.reg .rcx == some (.load 0 104 8) && w86s.S1.reg .rsp == some (.ptr 0 32) &&
    w86s.S1.reg .r14 == some (.load 0 632 8) && w86s.S1.reg .r15 == some (.lit 0) &&
    loadSym w86s.S1.mem 0 248 8 == .lit 0 && loadSym w86s.S1.mem 0 240 8 == .lit 8 &&
    loadSym w86s.S1.mem 0 232 8 == .lit 0 &&
    loadSym w86s.S1.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym w86s.S1.mem 0 216 8 == .reg .r13 &&
    writesWithin w86s.S1 [(0, 208, 224), (0, 232, 256)] && w86s.S1.regions == [832, 48]) = true := by
  decide +kernel

theorem w86s_ok2 : (keeps w86s.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14] &&
    w86s.S2.reg .rax == some (.lit 0) &&
    w86s.S2.reg .rbx == some (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64
      (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13)) && w86s.S2.reg .rsp == some (.ptr 0 32) &&
    w86s.S2.reg .r11 == some (.lit 0) && w86s.S2.reg .r15 == some (.reg .rbx) &&
    loadSym w86s.S2.mem 0 192 8 == .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul
      .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13) && loadSym w86s.S2.mem 0 64 8 == .lit 0 &&
    loadSym w86s.S2.mem 0 72 8 == .lit 0 &&
    loadSym w86s.S2.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) &&
    loadSym w86s.S2.mem 0 656 8 == .bin .add .W64 (.reg .rbx) (.lit 18446744073709551615) &&
    loadSym w86s.S2.mem 0 216 8 == .reg .r13 &&
    writesWithin w86s.S2 [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)] &&
    w86s.S2.regions == [832, 48]) = true := by
  decide +kernel

theorem w86s_ok0 : (csOk w86s.S0 && keeps w86s.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w86s.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w86s.S0.mem 1 32 8 == .lit 8 && loadSym w86s.S0.mem 1 24 8 == .lit 0 &&
    loadSym w86s.S0.mem 1 40 8 == .lit 0 && loadSym w86s.S0.mem 1 8 8 == .load 0 624 8 &&
    loadSym w86s.S0.mem 1 0 8 == .load 0 616 8 && loadSym w86s.S0.mem 1 16 8 == .load 0 632 8 &&
    writesWithin w86s.S0 [(0, 208, 224), (0, 232, 256), (1, 0, 48)] && w86s.S0.regions == [832, 48]) = true := by
  decide +kernel

theorem w808_ok : (w808.S0.reg .rsp == some (.ptr 0 32) && w808.S0.mem == [] && csOk w808.S1 &&
    w808.S1.reg .rdi == some (.load 0 512 8) && w808.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w808.S1.mem 0 24 8 == .retAddr && writesWithin w808.S1 [(0, 24, 32)] && w808.S1.regions == [832]) =
    true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksS
