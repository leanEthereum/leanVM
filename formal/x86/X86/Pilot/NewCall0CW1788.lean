module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the tables' columns (1788 to 1825) and an error past the bus (1790)

Each walk from its cut to its call or a cut; 1820 one walk per table (R15 fixed). Written by
`scratchpad/nc0c/genw1788.py`.
-/

namespace X86.Pilot.NewCall0CW1788

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1788: the tables' widths (region 1, `.A9`) copied to frame 608, R15 two, to the columns' loop (1820); an
error to 1790. -/
def S1788c : SState := (init [3392, 48] [(.rsp, .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.9",
    1)]).withAlign 0 4

sym_walk w1788c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1788 S1788c

theorem w1788c_ok : (keeps w1788c.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1788c.S0.reg .rax == some (.ptr 0 600) && w1788c.S0.reg .r15 == some (.lit 2) && w1788c.S0.reg .rsp == some
    (.ptr 0 16) && loadSym w1788c.S0.mem 0 608 8 == (.load 1 0 8) && loadSym w1788c.S0.mem 0 616 8 == (.load 1 8 8)
    && loadSym w1788c.S0.mem 0 624 8 == (.load 1 16 8) && loadSym w1788c.S0.mem 0 632 8 == (.load 1 24 8) && loadSym
    w1788c.S0.mem 0 640 8 == (.load 1 32 8) && loadSym w1788c.S0.mem 0 648 8 == (.load 1 40 8) && w1788c.S0.regions
    == [3392, 48] && writesWithin w1788c.S0 [(0, 608, 656)] && keeps w1788c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi,
    .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1788c.S1.reg .rsp == some (.ptr 0 16) && w1788c.S1.mem
    == [] && w1788c.S1.regions == [3392, 48]) = true := by
  decide +kernel

/-- From 1790: with no capacity (R14) to the heights' free (1615), else the point's free (frame 56). -/
def S1790c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1790c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1790 S1790c

theorem w1790c_ok : (keeps w1790c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1790c.S0.reg .rdi == some (.load 0 32 8) && w1790c.S0.reg .rbp == some (.lit 1) && w1790c.S0.reg .r13 == some
    (.ptr 0 1247) && w1790c.S0.reg .rsp == some (.ptr 0 16) && w1790c.S0.mem == [] && w1790c.S0.regions == [3392] &&
    keeps w1790c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1790c.S1.reg .rdi ==
    some (.load 0 56 8) && w1790c.S1.reg .rbp == some (.lit 1) && w1790c.S1.reg .r13 == some (.ptr 0 1247) &&
    w1790c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1790c.S1.mem 0 8 8 == .retAddr && w1790c.S1.regions == [3392]
    && writesWithin w1790c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 0's width (frame 608) to `skip_scalars`. -/
def S1820_2 : SState := (init [3392] [(.r15, .lit 2), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_2

theorem w1820_2_ok : (keeps w1820_2.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_2.S0.reg .r15 == some (.lit 2) && w1820_2.S0.reg .rsi == some (.load 0 608 8) && w1820_2.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_2.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_2.S0.mem 0 8 8 == .retAddr &&
    w1820_2.S0.regions == [3392] && writesWithin w1820_2.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 1's width (frame 616) to `skip_scalars`. -/
def S1820_3 : SState := (init [3392] [(.r15, .lit 3), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_3 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_3

theorem w1820_3_ok : (keeps w1820_3.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_3.S0.reg .r15 == some (.lit 3) && w1820_3.S0.reg .rsi == some (.load 0 616 8) && w1820_3.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_3.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_3.S0.mem 0 8 8 == .retAddr &&
    w1820_3.S0.regions == [3392] && writesWithin w1820_3.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 2's width (frame 624) to `skip_scalars`. -/
def S1820_4 : SState := (init [3392] [(.r15, .lit 4), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_4 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_4

theorem w1820_4_ok : (keeps w1820_4.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_4.S0.reg .r15 == some (.lit 4) && w1820_4.S0.reg .rsi == some (.load 0 624 8) && w1820_4.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_4.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_4.S0.mem 0 8 8 == .retAddr &&
    w1820_4.S0.regions == [3392] && writesWithin w1820_4.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 3's width (frame 632) to `skip_scalars`. -/
def S1820_5 : SState := (init [3392] [(.r15, .lit 5), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_5 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_5

theorem w1820_5_ok : (keeps w1820_5.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_5.S0.reg .r15 == some (.lit 5) && w1820_5.S0.reg .rsi == some (.load 0 632 8) && w1820_5.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_5.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_5.S0.mem 0 8 8 == .retAddr &&
    w1820_5.S0.regions == [3392] && writesWithin w1820_5.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 4's width (frame 640) to `skip_scalars`. -/
def S1820_6 : SState := (init [3392] [(.r15, .lit 6), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_6 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_6

theorem w1820_6_ok : (keeps w1820_6.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_6.S0.reg .r15 == some (.lit 6) && w1820_6.S0.reg .rsi == some (.load 0 640 8) && w1820_6.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_6.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_6.S0.mem 0 8 8 == .retAddr &&
    w1820_6.S0.regions == [3392] && writesWithin w1820_6.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1820: table 5's width (frame 648) to `skip_scalars`. -/
def S1820_7 : SState := (init [3392] [(.r15, .lit 7), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1820_7 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1820 S1820_7

theorem w1820_7_ok : (keeps w1820_7.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1820_7.S0.reg .r15 == some (.lit 7) && w1820_7.S0.reg .rsi == some (.load 0 648 8) && w1820_7.S0.reg .rdi ==
    some (.ptr 0 1232) && w1820_7.S0.reg .rsp == some (.ptr 0 8) && loadSym w1820_7.S0.mem 0 8 8 == .retAddr &&
    w1820_7.S0.regions == [3392] && writesWithin w1820_7.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1825: an error to 1790, the next table (1820), past the last `Sponge::sample`. -/
def S1825c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1825c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1825 S1825c

theorem w1825c_ok : (keeps w1825c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1825c.S0.reg .rsp == some (.ptr 0 16) && w1825c.S0.mem == [] && w1825c.S0.regions == [3392] &&
    keeps w1825c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1825c.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w1825c.S1.reg .rsp == some (.ptr 0 16) &&
    w1825c.S1.mem == [] && w1825c.S1.regions == [3392] && keeps w1825c.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8,
    .r9, .r10, .r11, .r13, .r14] && w1825c.S2.reg .rdi == some (.ptr 0 1232) && w1825c.S2.reg .r12 == some (.ptr 0
    1232) && w1825c.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w1825c.S2.reg .rsp == some (.ptr 0
    8) && loadSym w1825c.S2.mem 0 8 8 == .retAddr && w1825c.S2.regions == [3392] && writesWithin w1825c.S2 [(0, 8,
    16)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1788
