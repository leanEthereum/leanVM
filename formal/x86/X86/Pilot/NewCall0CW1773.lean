module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the tables' sumcheck (1773) and an error's heights (1798)

Each walk from its cut to its call or an error's cut; `hmxS k`: the maximum of the first `k + 1` words of region 1 as
the binary computes it. Written by `scratchpad/nc0c/genw1773.py`.
-/

namespace X86.Pilot.NewCall0CW1773

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The maximum of region 1's words 0 to `k`, by unsigned compares and `cmova`. -/
def hmxS : Nat → Sym
  | 0 => .load 1 0 8
  | k + 1 => .ite (.and (.not (.cmp .ult .W64 (hmxS k) (.load 1 (8 * (k + 1)) 8)))
      (.not (.cmp .eq .W64 (hmxS k) (.load 1 (8 * (k + 1)) 8)))) (hmxS k) (.load 1 (8 * (k + 1)) 8)

/-- From 1773: the heights' maximum (region 1, also at frame 32) to RDX, `replay_sumcheck(4, max, None)`. -/
def S1773c : SState := (((init [3392, 48] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .r15) 1 0).withAlias (.load 0 32 8) 1 0

sym_walk w1773c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1773 S1773c

theorem w1773c_ok : (keeps w1773c.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1773c.S0.reg .rax ==
    some (.lit 6) && w1773c.S0.reg .r13 == some (.ptr 0 1247) && w1773c.S0.reg .rcx == some (.lit 0) &&
    w1773c.S0.reg .rdx == some (hmxS 5) && w1773c.S0.reg .rsi == some (.lit 4) && w1773c.S0.reg .rdi == some (.ptr 0
    1232) && w1773c.S0.reg .rsp == some (.ptr 0 8) && loadSym w1773c.S0.mem 0 8 8 == .retAddr && w1773c.S0.regions
    == [3392, 48] && writesWithin w1773c.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1798: the heights (frame 32) to RDI, to their free (1615). -/
def S1798c : SState := (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1798c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547,
    2657, 2714] 1798 S1798c

theorem w1798c_ok : (keeps w1798c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1798c.S0.reg .rdi == some (.load 0 32 8) && w1798c.S0.reg .r13 == some (.ptr 0 1247) && w1798c.S0.reg .rsp ==
    some (.ptr 0 16) && w1798c.S0.mem == [] && w1798c.S0.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1773
