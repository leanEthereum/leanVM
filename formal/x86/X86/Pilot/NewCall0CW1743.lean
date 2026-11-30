module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus past its layers (1743 to 1759)

Each walk from its cut to its call or an error's cut. Written by `scratchpad/nc0c/genw1743.py`.
-/

namespace X86.Pilot.NewCall0CW1743

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1743: an error to the point's free (1804), else the point truncated to R12 and `replay_sumcheck(3, 4)` into
it. -/
def S1743c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1743c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1743 S1743c

theorem w1743c_ok : (keeps w1743c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1743c.S0.reg .rsp == some (.ptr 0 16) && w1743c.S0.mem == [] && w1743c.S0.regions == [3392] &&
    keeps w1743c.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1743c.S1.reg .rax == some (.ite
    (.cmp .ult .W64 (.reg .r12) (.load 0 496 8)) (.reg .r12) (.load 0 496 8)) && w1743c.S1.reg .rcx == some (.ptr 0
    480) && w1743c.S1.reg .rdx == some (.lit 4) && w1743c.S1.reg .rsi == some (.lit 3) && w1743c.S1.reg .rdi == some
    (.ptr 0 1232) && w1743c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1743c.S1.mem 0 8 8 == .retAddr &&
    w1743c.S1.regions == [3392] && loadSym w1743c.S1.mem 0 496 8 == (.ite (.cmp .ult .W64 (.reg .r12) (.load 0 496
    8)) (.reg .r12) (.load 0 496 8)) && writesWithin w1743c.S1 [(0, 8, 16), (0, 496, 504)]) = true := by
  decide +kernel

/-- From 1754: an error to the point's free (1804), else `next_scalar` into frame 592. -/
def S1754c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1754c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1754 S1754c

theorem w1754c_ok : (keeps w1754c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1754c.S0.reg .rsp == some (.ptr 0 16) && w1754c.S0.mem == [] && w1754c.S0.regions == [3392] &&
    keeps w1754c.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1754c.S1.reg
    .rsi == some (.ptr 0 1232) && w1754c.S1.reg .rdi == some (.ptr 0 592) && w1754c.S1.reg .rsp == some (.ptr 0 8)
    && loadSym w1754c.S1.mem 0 8 8 == .retAddr && w1754c.S1.regions == [3392] && writesWithin w1754c.S1 [(0, 8,
    16)]) = true := by
  decide +kernel

/-- From 1759: an error to the point's free (1804); the point's pointer to frame 56, its capacity and length to R14,
RBP, `sample`. -/
def S1759c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1759c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1759 S1759c

theorem w1759c_ok : (keeps w1759c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1759c.S0.reg .rsp == some (.ptr 0 16) && w1759c.S0.mem == [] && w1759c.S0.regions == [3392] &&
    keeps w1759c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] && w1759c.S1.reg .rdi == some
    (.load 0 32 8) && w1759c.S1.reg .rbp == some (.lit 1) && w1759c.S1.reg .r13 == some (.ptr 0 1247) &&
    w1759c.S1.reg .r14 == some (.load 0 480 8) && w1759c.S1.reg .rsp == some (.ptr 0 16) && w1759c.S1.mem == [] &&
    w1759c.S1.regions == [3392] && keeps w1759c.S2 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12] &&
    w1759c.S2.reg .rax == some (.load 0 488 8) && w1759c.S2.reg .rdi == some (.ptr 0 1232) && w1759c.S2.reg .rbp ==
    some (.load 0 496 8) && w1759c.S2.reg .r13 == some (.ptr 0 1247) && w1759c.S2.reg .r14 == some (.load 0 480 8)
    && w1759c.S2.reg .r15 == some (.load 0 32 8) && w1759c.S2.reg .rsp == some (.ptr 0 8) && loadSym w1759c.S2.mem 0
    8 8 == .retAddr && w1759c.S2.regions == [3392] && loadSym w1759c.S2.mem 0 56 8 == .load 0 488 8 && writesWithin
    w1759c.S2 [(0, 8, 16), (0, 56, 64)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1743
