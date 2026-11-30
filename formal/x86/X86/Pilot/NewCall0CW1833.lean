module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the replay's tail past the columns (1833 to 1858)

Each walk from its cut to its call or a cut. Written by `scratchpad/nc0c/genw1833.py`.
-/

namespace X86.Pilot.NewCall0CW1833

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1833: the stream offset to R15, `replay_keccak(12)` at the KECCAK height (region 1, the heights, also at
frame 32). -/
def S1833c : SState := (((init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.load 0 32 8) 1 0)

sym_walk w1833c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1833 S1833c

theorem w1833c_ok : (keeps w1833c.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r14] && w1833c.S0.reg .rax == some (.load 0
    32 8) && w1833c.S0.reg .rcx == some (.load 1 40 8) && w1833c.S0.reg .rdx == some (.lit 12) && w1833c.S0.reg .rsi
    == some (.load 0 96 8) && w1833c.S0.reg .rdi == some (.ptr 0 1232) && w1833c.S0.reg .r12 == some (.ptr 0 1232)
    && w1833c.S0.reg .r13 == some (.ptr 0 1247) && w1833c.S0.reg .r15 == some (.load 0 1568 8) && w1833c.S0.reg .rsp
    == some (.ptr 0 8) && loadSym w1833c.S0.mem 0 8 8 == .retAddr && w1833c.S0.regions == [3392, 48] && writesWithin
    w1833c.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1840: an error to 1790, else the stream offset to R12, `grind_check(13)`. -/
def S1840c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1840c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1840 S1840c

theorem w1840c_ok : (keeps w1840c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1840c.S0.reg .rsp == some (.ptr 0 16) && w1840c.S0.mem == [] && w1840c.S0.regions == [3392] &&
    keeps w1840c.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w1840c.S1.reg .rsi ==
    some (.lit 13) && w1840c.S1.reg .rdi == some (.ptr 0 1232) && w1840c.S1.reg .r12 == some (.load 0 1568 8) &&
    w1840c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1840c.S1.mem 0 8 8 == .retAddr && w1840c.S1.regions == [3392]
    && writesWithin w1840c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1846: an error to 1790, else `skip_samples(16)`. -/
def S1846c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1846c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1846 S1846c

theorem w1846c_ok : (keeps w1846c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w1846c.S0.reg .rsp == some (.ptr 0 16) && w1846c.S0.mem == [] && w1846c.S0.regions == [3392] &&
    keeps w1846c.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1846c.S1.reg .rsi ==
    some (.lit 16) && w1846c.S1.reg .rdi == some (.ptr 0 1232) && w1846c.S1.reg .r13 == some (.ptr 0 1232) &&
    w1846c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1846c.S1.mem 0 8 8 == .retAddr && w1846c.S1.regions == [3392]
    && writesWithin w1846c.S1 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1852: `Sponge::sample`. -/
def S1852c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1852c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1852 S1852c

theorem w1852c_ok : (keeps w1852c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1852c.S0.reg .rdi == some (.ptr 0 1232) && w1852c.S0.reg .r13 == some (.ptr 0 1232) && w1852c.S0.reg .rsp ==
    some (.ptr 0 8) && loadSym w1852c.S0.mem 0 8 8 == .retAddr && w1852c.S0.regions == [3392] && writesWithin
    w1852c.S0 [(0, 8, 16)]) = true := by
  decide +kernel

/-- From 1854: `replay_whir` at `stack_log` (frame 48) and the rate (frame 72). -/
def S1854c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1854c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1854 S1854c

theorem w1854c_ok : (keeps w1854c.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1854c.S0.reg .rdx == some (.load 0 72 8) && w1854c.S0.reg .rsi == some (.load 0 48 8) && w1854c.S0.reg .rdi ==
    some (.ptr 0 1232) && w1854c.S0.reg .r13 == some (.ptr 0 1232) && w1854c.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w1854c.S0.mem 0 8 8 == .retAddr && w1854c.S0.regions == [3392] && writesWithin w1854c.S0 [(0, 8, 16)]) =
    true := by
  decide +kernel

/-- From 1858: an error, the stream's or the openings' offset short of its end (the proof record, region 1, also at
frame 1560) to 1790; else the heights' free. -/
def S1858c : SState := (((init [3392, 48] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load
    0 1560 8) 1 0)

sym_walk w1858c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517,
    2547, 2657, 2714] 1858 S1858c

theorem w1858c_ok : (keeps w1858c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14,
    .r15] && w1858c.S0.reg .r13 == some (.ptr 0 1232) && w1858c.S0.reg .rsp == some (.ptr 0 16) && w1858c.S0.mem ==
    [] && w1858c.S0.regions == [3392, 48] && keeps w1858c.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r14, .r15] && w1858c.S1.reg .rax == some (.load 0 1560 8) && w1858c.S1.reg .rcx == some (.load 0 1568 8)
    && w1858c.S1.reg .r13 == some (.ptr 0 1232) && w1858c.S1.reg .rsp == some (.ptr 0 16) && w1858c.S1.mem == [] &&
    w1858c.S1.regions == [3392, 48] && keeps w1858c.S2 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12,
    .r14, .r15] && w1858c.S2.reg .rax == some (.load 0 1560 8) && w1858c.S2.reg .rcx == some (.load 0 1576 8) &&
    w1858c.S2.reg .r13 == some (.ptr 0 1232) && w1858c.S2.reg .rsp == some (.ptr 0 16) && w1858c.S2.mem == [] &&
    w1858c.S2.regions == [3392, 48] && keeps w1858c.S3 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14,
    .r15] && w1858c.S3.reg .rax == some (.load 0 1560 8) && w1858c.S3.reg .rcx == some (.load 0 1576 8) &&
    w1858c.S3.reg .rdi == some (.load 0 32 8) && w1858c.S3.reg .r13 == some (.ptr 0 1232) && w1858c.S3.reg .rsp ==
    some (.ptr 0 8) && loadSym w1858c.S3.mem 0 8 8 == .retAddr && w1858c.S3.regions == [3392, 48] && writesWithin
    w1858c.S3 [(0, 8, 16)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1833
