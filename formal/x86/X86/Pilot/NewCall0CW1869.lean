module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the fresh point's vector (1869 to 1932)

Each walk from its cut to its call or a cut, 1901 and 1932 cut so each walk reaches one call. Written by
`scratchpad/nc0c/genw1869.py`.
-/

namespace X86.Pilot.NewCall0CW1869

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1869: the summary's words to frame 336..416; `point.len() * 16` zero to 1901, else `__rust_alloc`. -/
def S1869c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1869c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1869 S1869c

theorem w1869c_ok : (keeps w1869c.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1869c.S0.reg .rdi == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) && w1869c.S0.reg .r13 == some (.ptr 0 1232) &&
    w1869c.S0.reg .rsp == some (.ptr 0 16) && loadSym w1869c.S0.mem 0 408 8 == .reg .r12 && loadSym w1869c.S0.mem 0
    400 8 == .reg .r15 && loadSym w1869c.S0.mem 0 392 8 == .load 0 72 8 && loadSym w1869c.S0.mem 0 384 8 == .load 0
    64 8 && loadSym w1869c.S0.mem 0 376 8 == .reg .rbp && loadSym w1869c.S0.mem 0 368 8 == .load 0 56 8 && loadSym
    w1869c.S0.mem 0 360 8 == .reg .r14 && loadSym w1869c.S0.mem 0 352 8 == .lit 6 && loadSym w1869c.S0.mem 0 344 8
    == .reg .rbx && loadSym w1869c.S0.mem 0 336 8 == .lit 6 && w1869c.S0.regions == [3392] && writesWithin w1869c.S0
    [(0, 336, 416)] && keeps w1869c.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1869c.S1.reg .rdi == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) && w1869c.S1.reg .r13 == some (.ptr 0 1232) &&
    w1869c.S1.reg .rsp == some (.ptr 0 16) && loadSym w1869c.S1.mem 0 408 8 == .reg .r12 && loadSym w1869c.S1.mem 0
    400 8 == .reg .r15 && loadSym w1869c.S1.mem 0 392 8 == .load 0 72 8 && loadSym w1869c.S1.mem 0 384 8 == .load 0
    64 8 && loadSym w1869c.S1.mem 0 376 8 == .reg .rbp && loadSym w1869c.S1.mem 0 368 8 == .load 0 56 8 && loadSym
    w1869c.S1.mem 0 360 8 == .reg .r14 && loadSym w1869c.S1.mem 0 352 8 == .lit 6 && loadSym w1869c.S1.mem 0 344 8
    == .reg .rbx && loadSym w1869c.S1.mem 0 336 8 == .lit 6 && w1869c.S1.regions == [3392] && writesWithin w1869c.S1
    [(0, 336, 416)] && keeps w1869c.S2 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1869c.S2.reg
    .rsi == some (.lit 8) && w1869c.S2.reg .rdi == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) && w1869c.S2.reg .r13
    == some (.ptr 0 1232) && w1869c.S2.reg .rsp == some (.ptr 0 8) && loadSym w1869c.S2.mem 0 8 8 == .retAddr &&
    loadSym w1869c.S2.mem 0 408 8 == .reg .r12 && loadSym w1869c.S2.mem 0 400 8 == .reg .r15 && loadSym
    w1869c.S2.mem 0 392 8 == .load 0 72 8 && loadSym w1869c.S2.mem 0 384 8 == .load 0 64 8 && loadSym w1869c.S2.mem
    0 376 8 == .reg .rbp && loadSym w1869c.S2.mem 0 368 8 == .load 0 56 8 && loadSym w1869c.S2.mem 0 360 8 == .reg
    .r14 && loadSym w1869c.S2.mem 0 352 8 == .lit 6 && loadSym w1869c.S2.mem 0 344 8 == .reg .rbx && loadSym
    w1869c.S2.mem 0 336 8 == .lit 6 && w1869c.S2.regions == [3392] && writesWithin w1869c.S2 [(0, 8, 16), (0, 336,
    416)]) = true := by
  decide +kernel

/-- From 1897: a null block traps; else the fresh vector's header (capacity RBP, the block, length 0) at frame 1232,
`reserve(len)`. -/
def S1897c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1897c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1897 S1897c

theorem w1897c_ok : (keeps w1897c.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1897c.S0.reg .rcx == some (.reg .rbp) && w1897c.S0.reg .r13 == some (.ptr 0 1232) && w1897c.S0.reg .rsp == some
    (.ptr 0 16) && w1897c.S0.mem == [] && w1897c.S0.regions == [3392] && keeps w1897c.S1 [.rax, .rbx, .rdx, .rbp,
    .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1897c.S1.reg .rcx == some (.reg .rbp) && w1897c.S1.reg .rsi == some
    (.reg .rbp) && w1897c.S1.reg .rdi == some (.ptr 0 1232) && w1897c.S1.reg .r13 == some (.ptr 0 1232) &&
    w1897c.S1.reg .rsp == some (.ptr 0 8) && loadSym w1897c.S1.mem 0 8 8 == .retAddr && loadSym w1897c.S1.mem 0 1248
    8 == .lit 0 && loadSym w1897c.S1.mem 0 1240 8 == .reg .rax && loadSym w1897c.S1.mem 0 1232 8 == .reg .rbp &&
    w1897c.S1.regions == [3392] && writesWithin w1897c.S1 [(0, 8, 16), (0, 1232, 1256)]) = true := by
  decide +kernel

/-- From 1901: the empty vector's header (capacity 0, dangling 8, length 0) at frame 1232, `reserve(len)`. -/
def S1901c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1901c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1901 S1901c

theorem w1901c_ok : (keeps w1901c.S0 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1901c.S0.reg
    .rax == some (.lit 8) && w1901c.S0.reg .rcx == some (.lit 0) && w1901c.S0.reg .rsi == some (.reg .rbp) &&
    w1901c.S0.reg .rdi == some (.ptr 0 1232) && w1901c.S0.reg .r13 == some (.ptr 0 1232) && w1901c.S0.reg .rsp ==
    some (.ptr 0 8) && loadSym w1901c.S0.mem 0 8 8 == .retAddr && loadSym w1901c.S0.mem 0 1248 8 == .lit 0 &&
    loadSym w1901c.S0.mem 0 1240 8 == .lit 8 && loadSym w1901c.S0.mem 0 1232 8 == .lit 0 && w1901c.S0.regions ==
    [3392] && writesWithin w1901c.S0 [(0, 8, 16), (0, 1232, 1256)]) = true := by
  decide +kernel

/-- From 1911: the fresh vector's pointer and length to frame 96 and 88; an empty point to 1932, else the copy's
loop (RAX the end of the vector's elements, RCX 8, RDX 0, RBP `-len`). -/
def S1911c : SState := (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1911c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1911 S1911c

theorem w1911c_ok : (keeps w1911c.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1911c.S0.reg .rax == some (.load 0 1248 8) && w1911c.S0.reg .r13 == some (.ptr 0 1232) && w1911c.S0.reg .rsp ==
    some (.ptr 0 16) && loadSym w1911c.S0.mem 0 88 8 == .load 0 1248 8 && loadSym w1911c.S0.mem 0 96 8 == .load 0
    1240 8 && w1911c.S0.regions == [3392] && writesWithin w1911c.S0 [(0, 88, 104)] && keeps w1911c.S1 [.rbx, .rsi,
    .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1911c.S1.reg .rax == some (.bin .add .W64 (.load 0 1240 8)
    (.bin .shl .W64 (.load 0 1248 8) (.lit 4))) && w1911c.S1.reg .rcx == some (.lit 8) && w1911c.S1.reg .rdx == some
    (.lit 0) && w1911c.S1.reg .rbp == some (.un .neg .W64 (.reg .rbp)) && w1911c.S1.reg .r13 == some (.ptr 0 1232)
    && w1911c.S1.reg .rsp == some (.ptr 0 16) && loadSym w1911c.S1.mem 0 88 8 == .load 0 1248 8 && loadSym
    w1911c.S1.mem 0 96 8 == .load 0 1240 8 && w1911c.S1.regions == [3392] && writesWithin w1911c.S1 [(0, 88, 104)])
    = true := by
  decide +kernel

/-- From 1923: one element copied (the point's at frame 56 plus RCX - 8, region 1 from 8 below, to RAX plus RCX - 8,
region 2); back, or the length fixed at frame 88 and 1932. -/
def S1923c : SState := (((init [3392, 16, 16] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.load 0 56 8) (.reg .rcx)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .rcx)) 2 8

sym_walk w1923c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1923 S1923c

theorem w1923c_ok : (keeps w1923c.S0 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1923c.S0.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w1923c.S0.reg .rdx == some (.bin .sub .W64
    (.reg .rdx) (.lit 1)) && w1923c.S0.reg .rsi == some (.load 0 56 8) && w1923c.S0.reg .r13 == some (.ptr 0 1232)
    && w1923c.S0.reg .rsp == some (.ptr 0 16) && loadSym w1923c.S0.mem 2 8 8 == .load 1 8 8 && loadSym w1923c.S0.mem
    2 0 8 == .load 1 0 8 && w1923c.S0.regions == [3392, 16, 16] && writesWithin w1923c.S0 [(2, 0, 16)] && keeps
    w1923c.S1 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1923c.S1.reg .rcx == some (.bin
    .add .W64 (.lit 16) (.reg .rcx)) && w1923c.S1.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    w1923c.S1.reg .rsi == some (.load 0 56 8) && w1923c.S1.reg .r13 == some (.ptr 0 1232) && w1923c.S1.reg .rsp ==
    some (.ptr 0 16) && loadSym w1923c.S1.mem 0 88 8 == .bin .sub .W64 (.load 0 88 8) (.bin .sub .W64 (.reg .rdx)
    (.lit 1)) && loadSym w1923c.S1.mem 2 8 8 == .load 1 8 8 && loadSym w1923c.S1.mem 2 0 8 == .load 1 0 8 &&
    w1923c.S1.regions == [3392, 16, 16] && writesWithin w1923c.S1 [(0, 88, 96), (2, 0, 16)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1869
