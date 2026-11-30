module

public import X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walk from 56 past the last child

`w56e`: from the points' loop head with every child checked, so no child's region (`w56` holds child `i`'s, which
past the last is not the children's): the exits to 81 and, with no child, to 174; the turn's read is a stuck leaf
its test refutes.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

def S56e : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w56e := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1372, 1532, 1580] 56 S56e

theorem w56e_ok : (keeps w56e.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w56e.S0.reg .rax ==
    some (.lit 8) && w56e.S0.reg .rcx == some (.lit 0) && w56e.S0.reg .rdx == some (.lit 8) && w56e.S0.reg .rsp == some
    (.ptr 0 32) && w56e.S0.reg .r12 == some (.lit 0) && loadSym w56e.S0.mem 0 40 8 == .lit 8 && loadSym w56e.S0.mem 0 48
    8 == .lit 0 && loadSym w56e.S0.mem 0 352 8 == .lit 0 && loadSym w56e.S0.mem 0 344 8 == .lit 8 && loadSym w56e.S0.mem
    0 336 8 == .lit 0 && loadSym w56e.S0.mem 0 38 1 == .un (.bytes 0 1) .W64 (.ite (.not (.cmp .eq .W64 (.bin .and .W64
    (.reg .r8) (.reg .r8)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w56e.S0.mem 0 432 8 == .lit 0 && loadSym w56e.S0.mem
    0 208 8 == .lit 0 && loadSym w56e.S0.mem 0 424 8 == .lit 8 && loadSym w56e.S0.mem 0 416 8 == .lit 0 && loadSym
    w56e.S0.mem 0 128 8 == .reg .rdx && loadSym w56e.S0.mem 0 120 8 == .reg .r8 && loadSym w56e.S0.mem 0 216 8 == .reg
    .rsi && loadSym w56e.S0.mem 0 280 8 == .reg .r9 && loadSym w56e.S0.mem 0 272 8 == .reg .rdi && loadSym w56e.S0.mem 0
    672 8 == .reg .r10 && loadSym w56e.S0.mem 0 56 8 == .reg .r11 && writesWithin w56e.S0 [(0, 38, 39), (0, 40, 64), (0,
    120, 136), (0, 208, 224), (0, 272, 288), (0, 336, 360), (0, 416, 440), (0, 672, 680)] && w56e.S0.regions == [1424]
    && keeps w56e.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w56e.S1.reg .rax == some
    (.lit 0) && w56e.S1.reg .rcx == some (.bin .add .W64 (.reg .r11) (.bin .mul .W64 (.reg .r11) (.lit 4))) &&
    w56e.S1.reg .rsp == some (.ptr 0 32) && w56e.S1.reg .r12 == some (.lit 0) && loadSym w56e.S1.mem 0 112 8 == .reg
    .r13 && loadSym w56e.S1.mem 0 80 8 == .reg .r14 && loadSym w56e.S1.mem 0 128 8 == .reg .rdx && loadSym w56e.S1.mem 0
    120 8 == .reg .r8 && loadSym w56e.S1.mem 0 216 8 == .reg .rsi && loadSym w56e.S1.mem 0 280 8 == .reg .r9 && loadSym
    w56e.S1.mem 0 272 8 == .reg .rdi && loadSym w56e.S1.mem 0 672 8 == .reg .r10 && loadSym w56e.S1.mem 0 56 8 == .reg
    .r11 && writesWithin w56e.S1 [(0, 56, 64), (0, 80, 88), (0, 112, 136), (0, 216, 224), (0, 272, 288), (0, 672, 680)]
    && w56e.S1.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
