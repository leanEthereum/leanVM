module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the layouts' frees on a failed check (1969 to 1980)

`w1969_j`: from 1969 with R14 `8 + 32 j` fixed, so the capacity and pointer loads are frame words. Cuts 1974
and 1980 so each walk reaches one call. Written by `scratchpad/nc0c/genw1969.py`.
-/

namespace X86.Pilot.NewCall0CW1969

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1969: layout 0's capacity (frame 2256) zero to 1974, else `free` of its offsets (frame 2264). -/
def S1969_0 : SState := (init [3392] [(.r14, .lit 8), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1969_0 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 1974, 1980, 2058, 2089, 2122, 2166, 2241, 2262,
    2332, 2417, 2451, 2517, 2547, 2657, 2714] 1969 S1969_0

theorem w1969_0_ok : (keeps w1969_0.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w1969_0.S0.reg .r14 == some (.lit 8) && w1969_0.S0.reg .rsp == some (.ptr 0 16) && w1969_0.S0.mem == []
    && w1969_0.S0.regions == [3392] && keeps w1969_0.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r13, .r15] && w1969_0.S1.reg .r14 == some (.lit 8) && w1969_0.S1.reg .rdi == some (.load 0 2264 8) &&
    w1969_0.S1.reg .rsp == some (.ptr 0 8) && loadSym w1969_0.S1.mem 0 8 8 == .retAddr && w1969_0.S1.regions ==
    [3392] && writesWithin w1969_0.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1969: layout 1's capacity (frame 2288) zero to 1974, else `free` of its offsets (frame 2296). -/
def S1969_1 : SState := (init [3392] [(.r14, .lit 40), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1969_1 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 1974, 1980, 2058, 2089, 2122, 2166, 2241, 2262,
    2332, 2417, 2451, 2517, 2547, 2657, 2714] 1969 S1969_1

theorem w1969_1_ok : (keeps w1969_1.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w1969_1.S0.reg .r14 == some (.lit 40) && w1969_1.S0.reg .rsp == some (.ptr 0 16) && w1969_1.S0.mem ==
    [] && w1969_1.S0.regions == [3392] && keeps w1969_1.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10,
    .r11, .r12, .r13, .r15] && w1969_1.S1.reg .r14 == some (.lit 40) && w1969_1.S1.reg .rdi == some (.load 0 2296 8)
    && w1969_1.S1.reg .rsp == some (.ptr 0 8) && loadSym w1969_1.S1.mem 0 8 8 == .retAddr && w1969_1.S1.regions ==
    [3392] && writesWithin w1969_1.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1969: layout 2's capacity (frame 2320) zero to 1974, else `free` of its offsets (frame 2328). -/
def S1969_2 : SState := (init [3392] [(.r14, .lit 72), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1969_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 1974, 1980, 2058, 2089, 2122, 2166, 2241, 2262,
    2332, 2417, 2451, 2517, 2547, 2657, 2714] 1969 S1969_2

theorem w1969_2_ok : (keeps w1969_2.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w1969_2.S0.reg .r14 == some (.lit 72) && w1969_2.S0.reg .rsp == some (.ptr 0 16) && w1969_2.S0.mem ==
    [] && w1969_2.S0.regions == [3392] && keeps w1969_2.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10,
    .r11, .r12, .r13, .r15] && w1969_2.S1.reg .r14 == some (.lit 72) && w1969_2.S1.reg .rdi == some (.load 0 2328 8)
    && w1969_2.S1.reg .rsp == some (.ptr 0 8) && loadSym w1969_2.S1.mem 0 8 8 == .retAddr && w1969_2.S1.regions ==
    [3392] && writesWithin w1969_2.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1974: R14 up 32; to 1969, or past the last layout BPL one, R14 2 and 1980. -/
def S1974c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1974c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 1974, 1980, 2058, 2089, 2122, 2166, 2241, 2262,
    2332, 2417, 2451, 2517, 2547, 2657, 2714] 1974 S1974c

theorem w1974c_ok : (keeps w1974c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w1974c.S0.reg .r14 == some (.bin .add .W64 (.lit 32) (.reg .r14)) && w1974c.S0.reg .rsp == some (.ptr 0
    16) && w1974c.S0.mem == [] && w1974c.S0.regions == [3392] && keeps w1974c.S1 [.rax, .rbx, .rcx, .rdx, .rsi,
    .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1974c.S1.reg .rbp == some (.bin .merge .W8 (.reg .rbp) (.lit
    1)) && w1974c.S1.reg .r14 == some (.lit 2) && w1974c.S1.reg .rsp == some (.ptr 0 16) && w1974c.S1.mem == [] &&
    w1974c.S1.regions == [3392]) = true := by
  decide +kernel

/-- From 1980: `<Vec<Block> as Drop>::drop(RBX, R12)`, the push blocks. -/
def S1980c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1980c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 1974, 1980, 2058, 2089, 2122, 2166, 2241, 2262,
    2332, 2417, 2451, 2517, 2547, 2657, 2714] 1980 S1980c

theorem w1980c_ok : (keeps w1980c.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1980c.S0.reg .rsi == some (.reg .r12) && w1980c.S0.reg .rdi == some (.reg .rbx) && w1980c.S0.reg .rsp == some
    (.ptr 0 8) && loadSym w1980c.S0.mem 0 8 8 == .retAddr && w1980c.S0.regions == [3392] && writesWithin w1980c.S0
    [(0, 8, 16)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1969
