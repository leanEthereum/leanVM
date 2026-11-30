module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers (1661 to 1731) and the frees (1799 to 1809)

Each walk from its cut, stopping at the cuts 1705, 1719, 1727, 1731, 1799, 1804, 1809 too so it reaches at most
one call. Written by `scratchpad/nc0c/genw1661.py`.
-/

namespace X86.Pilot.NewCall0CW1661

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1661: the layer to frame 80, its parity to R14, `sample`. -/
def S1661c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1661c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1661 S1661c

theorem w1661c_ok : (keeps w1661c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1661c.S0.reg .rdi == some (.ptr 0 1232) && w1661c.S0.reg .r15 == some (.ptr 0 1232) && w1661c.S0.reg .r14 ==
    some (.bin .and .W32 (.reg .r14) (.lit 1)) && w1661c.S0.reg .rsp == some (.ptr 0 8) && loadSym w1661c.S0.mem 0 8
    8 == .retAddr && w1661c.S0.regions == [3392] && loadSym w1661c.S0.mem 0 80 8 == .reg .r14 && writesWithin
    w1661c.S0 [(0, 8, 16), (0, 80, 88)]) = true := by
  decide +kernel

/-- From 1667: the challenges' vector empty (frame 592), `replay_sumcheck((4 >> parity) + 1, point.len)`. -/
def S1667c : SState := (init [3392] [(.r15, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1667c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1667 S1667c

theorem w1667c_ok : (keeps w1667c.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w1667c.S0.reg .rax ==
    some (.lit 4) && w1667c.S0.reg .rcx == some (.ptr 0 592) && w1667c.S0.reg .rdx == some (.load 0 496 8) &&
    w1667c.S0.reg .rsi == some (.bin .add .W64 (.bin .shr .W64 (.lit 4) (.reg .r14)) (.lit 1)) && w1667c.S0.reg .rdi
    == some (.ptr 0 1232) && w1667c.S0.reg .r15 == some (.ptr 0 1232) && w1667c.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w1667c.S0.mem 0 8 8 == .retAddr && w1667c.S0.regions == [3392] && loadSym w1667c.S0.mem 0 592 8 == .lit
    0 && loadSym w1667c.S0.mem 0 600 8 == .lit 8 && loadSym w1667c.S0.mem 0 608 8 == .lit 0 && writesWithin
    w1667c.S0 [(0, 8, 16), (0, 592, 616)]) = true := by
  decide +kernel

/-- From 1678: an error to the frees (1799), else `skip_scalars(12 >> parity)`. -/
def S1678c : SState := (init [3392] [(.r15, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1678c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1678 S1678c

theorem w1678c_ok : (keeps w1678c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14] && w1678c.S0.reg .r15 == some (.ptr 0 1232) && w1678c.S0.reg .rsp == some (.ptr 0 16) && w1678c.S0.mem ==
    [] && w1678c.S0.regions == [3392] && keeps w1678c.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14] && w1678c.S1.reg .rax == some (.lit 12) && w1678c.S1.reg .rsi == some (.bin .shr .W64 (.lit 12) (.reg
    .r14)) && w1678c.S1.reg .rdi == some (.ptr 0 1232) && w1678c.S1.reg .r15 == some (.ptr 0 1232) && w1678c.S1.reg
    .rsp == some (.ptr 0 8) && loadSym w1678c.S1.mem 0 8 8 == .retAddr && w1678c.S1.regions == [3392] &&
    writesWithin w1678c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1684: an error to the frees (1799), else the step (frame 56), the length (RBP) and `16 len` (frame 104),
R14 zero. -/
def S1684c : SState := (init [3392] [(.r15, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1684c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1684 S1684c

theorem w1684c_ok : (keeps w1684c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14] && w1684c.S0.reg .r15 == some (.ptr 0 1232) && w1684c.S0.reg .rsp == some (.ptr 0 16) && w1684c.S0.mem ==
    [] && w1684c.S0.regions == [3392] && keeps w1684c.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12,
    .r13] && w1684c.S1.reg .rax == some (.bin .shl .W64 (.load 0 608 8) (.lit 4)) && w1684c.S1.reg .rbp == some
    (.load 0 608 8) && w1684c.S1.reg .r14 == some (.lit 0) && w1684c.S1.reg .r15 == some (.ptr 0 1232) &&
    w1684c.S1.reg .rsp == some (.ptr 0 16) && w1684c.S1.regions == [3392] && loadSym w1684c.S1.mem 0 104 8 == .bin
    .shl .W64 (.load 0 608 8) (.lit 4) && loadSym w1684c.S1.mem 0 56 8 == .bin .sub .W64 (.lit 2) (.reg .r14) &&
    writesWithin w1684c.S1 [(0, 56, 64), (0, 104, 112)]) = true := by
  decide +kernel

/-- From 1694: `sample`. -/
def S1694c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1694c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1694 S1694c

theorem w1694c_ok : (keeps w1694c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w1694c.S0.reg .rdi == some (.ptr 0 1232) && w1694c.S0.reg .rsp == some (.ptr 0 8) && loadSym
    w1694c.S0.mem 0 8 8 == .retAddr && w1694c.S0.regions == [3392] && writesWithin w1694c.S0 [(0, 8, 16)]) = true :=
    by
  decide +kernel

/-- From 1697: room to 1705, else the challenge to R15, R13 and `grow_one`. -/
def S1697c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1697c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1697 S1697c

theorem w1697c_ok : (keeps w1697c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1697c.S0.reg .rsp == some (.ptr 0 16) && w1697c.S0.mem == [] && w1697c.S0.regions == [3392] &&
    keeps w1697c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w1697c.S1.reg .rdi ==
    some (.ptr 0 592) && w1697c.S1.reg .r13 == some (.reg .rdx) && w1697c.S1.reg .r15 == some (.reg .rax) &&
    w1697c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1697c.S1.mem 0 8 8 == .retAddr && w1697c.S1.regions == [3392]
    && writesWithin w1697c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1703: the challenge back to RAX, RDX. -/
def S1703c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1703c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1703 S1703c

theorem w1703c_ok : (keeps w1703c.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1703c.S0.reg .rax == some (.reg .r15) && w1703c.S0.reg .rdx == some (.reg .r13) && w1703c.S0.reg .rsp == some
    (.ptr 0 16) && w1703c.S0.mem == [] && w1703c.S0.regions == [3392]) = true := by
  decide +kernel

/-- From 1705: the slot (R15); below the length `memmove` of `16 len0` bytes one slot up, RDX to frame 88. -/
def S1705c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1705c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1705 S1705c

theorem w1705c_ok : (keeps w1705c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14] && w1705c.S0.reg .r15 == some (.bin .add .W64 (.load 0 600 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    w1705c.S0.reg .rsp == some (.ptr 0 16) && w1705c.S0.mem == [] && w1705c.S0.regions == [3392] && keeps w1705c.S1
    [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w1705c.S1.reg .rdx == some (.load 0 104 8) &&
    w1705c.S1.reg .rsi == some (.bin .add .W64 (.load 0 600 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    w1705c.S1.reg .rdi == some (.bin .add .W64 (.bin .add .W64 (.load 0 600 8) (.bin .shl .W64 (.reg .r14) (.lit
    4))) (.lit 16)) && w1705c.S1.reg .r13 == some (.reg .rax) && w1705c.S1.reg .r15 == some (.bin .add .W64 (.load 0
    600 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) && w1705c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1705c.S1.mem
    0 8 8 == .retAddr && w1705c.S1.regions == [3392] && loadSym w1705c.S1.mem 0 88 8 == .reg .rdx && writesWithin
    w1705c.S1 [(0, 8, 16), (0, 88, 96)]) = true := by
  decide +kernel

/-- From 1717: the challenge back to RAX, RDX. -/
def S1717c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1717c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1717 S1717c

theorem w1717c_ok : (keeps w1717c.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1717c.S0.reg .rax == some (.reg .r13) && w1717c.S0.reg .rdx == some (.load 0 88 8) && w1717c.S0.reg .rsp ==
    some (.ptr 0 16) && w1717c.S0.mem == [] && w1717c.S0.regions == [3392]) = true := by
  decide +kernel

/-- From 1719: the challenge stored at the slot (region 1), the length up; the next sample (1694) or past the
samples (1727). -/
def S1719c : SState := ((init [3392, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0

sym_walk w1719c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1719 S1719c

theorem w1719c_ok : (keeps w1719c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1719c.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w1719c.S0.reg .r14 == some (.bin .add .W64
    (.reg .r14) (.lit 1)) && w1719c.S0.reg .rsp == some (.ptr 0 16) && w1719c.S0.regions == [3392, 16] && loadSym
    w1719c.S0.mem 0 608 8 == .bin .add .W64 (.reg .rbp) (.lit 1) && loadSym w1719c.S0.mem 1 0 8 == .reg .rax &&
    loadSym w1719c.S0.mem 1 8 8 == .reg .rdx && writesWithin w1719c.S0 [(0, 608, 616), (1, 0, 16)]) = true := by
  decide +kernel

/-- From 1727: the old point's `free` when its capacity is nonzero. -/
def S1727c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1727c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1727 S1727c

theorem w1727c_ok : (keeps w1727c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1727c.S0.reg .rsp == some (.ptr 0 16) && w1727c.S0.mem == [] && w1727c.S0.regions == [3392] &&
    keeps w1727c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1727c.S1.reg .rdi == some (.load 0 488 8) && w1727c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1727c.S1.mem 0 8
    8 == .retAddr && w1727c.S1.regions == [3392] && writesWithin w1727c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1731: the point the challenges (frame 480 to 504), the layers left (R14); the next layer (1661), else
`skip_scalars(5)`. -/
def S1731c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1731c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1731 S1731c

theorem w1731c_ok : (keeps w1731c.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1731c.S0.reg .rax == some (.load 0 608 8) && w1731c.S0.reg .r14 == some (.bin .sub .W64 (.load 0 80 8) (.load 0
    56 8)) && w1731c.S0.reg .rsp == some (.ptr 0 16) && w1731c.S0.regions == [3392] && loadSym w1731c.S0.mem 0 480 8
    == .load 0 592 8 && loadSym w1731c.S0.mem 0 488 8 == .load 0 600 8 && loadSym w1731c.S0.mem 0 496 8 == .load 0
    608 8 && writesWithin w1731c.S0 [(0, 480, 504)] && keeps w1731c.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10,
    .r11, .r12, .r13, .r15] && w1731c.S1.reg .rax == some (.load 0 608 8) && w1731c.S1.reg .r14 == some (.bin .sub
    .W64 (.load 0 80 8) (.load 0 56 8)) && w1731c.S1.reg .rsi == some (.lit 5) && w1731c.S1.reg .rdi == some (.ptr 0
    1232) && w1731c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1731c.S1.mem 0 8 8 == .retAddr && w1731c.S1.regions
    == [3392] && loadSym w1731c.S1.mem 0 480 8 == .load 0 592 8 && loadSym w1731c.S1.mem 0 488 8 == .load 0 600 8 &&
    loadSym w1731c.S1.mem 0 496 8 == .load 0 608 8 && writesWithin w1731c.S1 [(0, 8, 16), (0, 480, 504)]) = true :=
    by
  decide +kernel

/-- From 1799: the challenges' `free` when their capacity is nonzero. -/
def S1799c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1799c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1799 S1799c

theorem w1799c_ok : (keeps w1799c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1799c.S0.reg .rsp == some (.ptr 0 16) && w1799c.S0.mem == [] && w1799c.S0.regions == [3392] &&
    keeps w1799c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1799c.S1.reg .rdi == some (.load 0 600 8) && w1799c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1799c.S1.mem 0 8
    8 == .retAddr && w1799c.S1.regions == [3392] && writesWithin w1799c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1804: the point's `free` when its capacity is nonzero. -/
def S1804c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1804c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1804 S1804c

theorem w1804c_ok : (keeps w1804c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1804c.S0.reg .rsp == some (.ptr 0 16) && w1804c.S0.mem == [] && w1804c.S0.regions == [3392] &&
    keeps w1804c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1804c.S1.reg .rdi == some (.load 0 488 8) && w1804c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1804c.S1.mem 0 8
    8 == .retAddr && w1804c.S1.regions == [3392] && writesWithin w1804c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1809: R13 the frame's 1247, RBP one, to the heights' free (1615). -/
def S1809c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1809c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1809 S1809c

theorem w1809c_ok : (keeps w1809c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1809c.S0.reg .rdi == some (.load 0 32 8) && w1809c.S0.reg .rbp == some (.lit 1) && w1809c.S0.reg .r13 == some
    (.ptr 0 1247) && w1809c.S0.reg .rsp == some (.ptr 0 16) && w1809c.S0.mem == [] && w1809c.S0.regions == [3392]) =
    true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1661
