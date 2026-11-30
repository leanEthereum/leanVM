module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s walks through a `cmov`'d pointer: the path's children (682) and the siblings (1092)

At 693 (1102) the children are loaded through RAX and RCX, each selected by `cmovae` (`cmove`) on a bit of the leaf
index: `w682c` (`w1092c`) runs to the loads with 693 (1102) a cut, each selected pointer an `ite`; `w693a`, `w693b`
(`w1102a`, `w1102b`) run from the loads to `malloc`, one per value of the bit, the sibling an alias region.
-/

namespace X86.Pilot.NewCall0SW682

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The path's selector at 693: bit `z - 1` of the leaf index (at 24) clear. -/
def c682 : SBool :=
  .not (.cmp .bit .W64 (.load 0 40 8) (.un (.zext .W8) .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r14)
    (.lit 18446744073709551615)))))

/-- The tree's selector at 1102: bit `z - 1` of the leaf index (R13) clear. -/
def c1092 : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.reg .r14) (.un .trunc .W32 (.bin .add .W64 (.reg .r12)
    (.lit 18446744073709551615)))) (.reg .r13)) (.lit 0)

/-- Walk `w682c` from directive 682 to the loads at 693. -/
def S682c : SState :=
  (init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w682c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 693] 682 S682c

theorem w682c_ok : (keeps w682c.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w682c.S0.reg .rax == some (.ite c682 (.ptr 0 272) (.reg .r12)) &&
    w682c.S0.reg .rcx == some (.ite c682 (.reg .r12) (.ptr 0 272)) && w682c.S0.reg .rbx == some (.ptr 0 2256) &&
    w682c.S0.reg .rsp == some (.ptr 0 16) && w682c.S0.reg .r13 == some (.ptr 0 912) &&
    w682c.S0.reg .r15 == some (.ptr 0 272) && loadSym w682c.S0.mem 0 280 8 == .load 0 920 8 &&
    loadSym w682c.S0.mem 0 272 8 == .load 0 912 8 && writesWithin w682c.S0 [(0, 272, 288)] &&
    w682c.S0.regions == [3392]) = true := by
  decide +kernel

/-- Walk `w693a` from the loads at 693, the bit clear: the node at 256 left, the sibling (R12) right. -/
def S693a : SState := ((init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r12), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
    (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0

sym_walk w693a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 693 S693a

theorem w693a_ok : (keeps w693a.S0 [.rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w693a.S0.reg .rax == some (.ptr 0 352) && w693a.S0.reg .rbx == some (.load 1 8 8) &&
    w693a.S0.reg .rcx == some (.reg .r12) && w693a.S0.reg .rdi == some (.lit 32) &&
    w693a.S0.reg .rbp == some (.load 0 272 8) && w693a.S0.reg .rsp == some (.ptr 0 8) &&
    w693a.S0.reg .r13 == some (.load 1 0 8) && w693a.S0.reg .r15 == some (.load 0 280 8) &&
    loadSym w693a.S0.mem 0 8 8 == .retAddr && loadSym w693a.S0.mem 0 360 8 == .load 1 8 8 &&
    loadSym w693a.S0.mem 0 352 8 == .load 1 0 8 && loadSym w693a.S0.mem 0 344 8 == .load 0 280 8 &&
    loadSym w693a.S0.mem 0 336 8 == .load 0 272 8 && writesWithin w693a.S0 [(0, 8, 16), (0, 336, 368)] &&
    w693a.S0.regions == [3392, 16]) = true := by
  decide +kernel

/-- Walk `w693b` from the loads at 693, the bit set: the sibling (R12) left, the node at 256 right. -/
def S693b : SState := ((init [3392, 16] [(.rax, .reg .r12), (.rcx, .ptr 0 272), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
    (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0

sym_walk w693b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 693 S693b

theorem w693b_ok : (keeps w693b.S0 [.rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w693b.S0.reg .rax == some (.ptr 0 352) && w693b.S0.reg .rbx == some (.load 0 280 8) &&
    w693b.S0.reg .rcx == some (.ptr 0 272) && w693b.S0.reg .rdi == some (.lit 32) &&
    w693b.S0.reg .rbp == some (.load 1 0 8) && w693b.S0.reg .rsp == some (.ptr 0 8) &&
    w693b.S0.reg .r13 == some (.load 0 272 8) && w693b.S0.reg .r15 == some (.load 1 8 8) &&
    loadSym w693b.S0.mem 0 8 8 == .retAddr && loadSym w693b.S0.mem 0 360 8 == .load 0 280 8 &&
    loadSym w693b.S0.mem 0 352 8 == .load 0 272 8 && loadSym w693b.S0.mem 0 344 8 == .load 1 8 8 &&
    loadSym w693b.S0.mem 0 336 8 == .load 1 0 8 && writesWithin w693b.S0 [(0, 8, 16), (0, 336, 368)] &&
    w693b.S0.regions == [3392, 16]) = true := by
  decide +kernel

/-- Walk `w1092c` from directive 1092 to the loads at 1102. -/
def S1092c : SState := (init [3392] [(.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1092c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714, 1102] 1092 S1092c

theorem w1092c_ok : (keeps w1092c.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1092c.S0.reg .rax == some (.ite c1092 (.ptr 0 272) (.reg .r15)) &&
    w1092c.S0.reg .rcx == some (.ite c1092 (.reg .r15) (.ptr 0 272)) && w1092c.S0.reg .rbx == some (.ptr 0 2256) &&
    w1092c.S0.reg .rsp == some (.ptr 0 16) && loadSym w1092c.S0.mem 0 280 8 == .load 0 168 8 &&
    loadSym w1092c.S0.mem 0 272 8 == .load 0 160 8 && writesWithin w1092c.S0 [(0, 272, 288)] &&
    w1092c.S0.regions == [3392]) = true := by
  decide +kernel

/-- Walk `w1102a` from the loads at 1102, the bit clear: the node at 256 left, the sibling (R15) right. -/
def S1102a : SState := ((init [3392, 16] [(.rax, .ptr 0 272), (.rcx, .reg .r15), (.rbx, .ptr 0 2256),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0

sym_walk w1102a := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1102 S1102a

theorem w1102a_ok : (keeps w1102a.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1102a.S0.reg .rax == some (.ptr 0 352) && w1102a.S0.reg .rbx == some (.ptr 0 2256) &&
    w1102a.S0.reg .rcx == some (.reg .r15) && w1102a.S0.reg .rdi == some (.lit 32) &&
    w1102a.S0.reg .rsp == some (.ptr 0 8) && loadSym w1102a.S0.mem 0 8 8 == .retAddr &&
    loadSym w1102a.S0.mem 0 360 8 == .load 1 8 8 && loadSym w1102a.S0.mem 0 352 8 == .load 1 0 8 &&
    loadSym w1102a.S0.mem 0 344 8 == .load 0 280 8 && loadSym w1102a.S0.mem 0 336 8 == .load 0 272 8 &&
    writesWithin w1102a.S0 [(0, 8, 16), (0, 336, 368)] && w1102a.S0.regions == [3392, 16]) = true := by
  decide +kernel

/-- Walk `w1102b` from the loads at 1102, the bit set: the sibling (R15) left, the node at 256 right. -/
def S1102b : SState := ((init [3392, 16] [(.rax, .reg .r15), (.rcx, .ptr 0 272), (.rbx, .ptr 0 2256),
    (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0

sym_walk w1102b := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1102 S1102b

theorem w1102b_ok : (keeps w1102b.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1102b.S0.reg .rax == some (.ptr 0 352) && w1102b.S0.reg .rbx == some (.ptr 0 2256) &&
    w1102b.S0.reg .rcx == some (.ptr 0 272) && w1102b.S0.reg .rdi == some (.lit 32) &&
    w1102b.S0.reg .rsp == some (.ptr 0 8) && loadSym w1102b.S0.mem 0 8 8 == .retAddr &&
    loadSym w1102b.S0.mem 0 360 8 == .load 0 280 8 && loadSym w1102b.S0.mem 0 352 8 == .load 0 272 8 &&
    loadSym w1102b.S0.mem 0 344 8 == .load 1 8 8 && loadSym w1102b.S0.mem 0 336 8 == .load 1 0 8 &&
    writesWithin w1102b.S0 [(0, 8, 16), (0, 336, 368)] && w1102b.S0.regions == [3392, 16]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0SW682
