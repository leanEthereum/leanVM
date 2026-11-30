module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `layout_of` and `try_map` (1932, 1946)

The walks from 1932 to `layout_of` and from 1946 to `try_map`. Written by `scratchpad/nc0c/genw1932.py`.
-/

namespace X86.Pilot.NewCall0CW1932

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1932: the copy's capacity to R15, `log_bytecode` (region 1, at frame 1080's word) to R13, the rows (region
2, at RBX) to frame 480..528, `layout_of(&frame 1232, log_bytecode, frame 64, &frame 480)`. -/
def S1932c : SState := (((init [3392, 8, 48] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
    (.load 0 1080 8) 1 0).withAlias (.reg .rbx) 2 0

sym_walk w1932c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1932 S1932c

theorem w1932c_ok : (keeps w1932c.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w1932c.S0.reg .rax == some
    (.load 0 1080 8) && w1932c.S0.reg .rcx == some (.ptr 0 480) && w1932c.S0.reg .rdx == some (.load 0 64 8) &&
    w1932c.S0.reg .rsi == some (.load 1 0 8) && w1932c.S0.reg .rdi == some (.ptr 0 1232) && w1932c.S0.reg .r13 ==
    some (.load 1 0 8) && w1932c.S0.reg .r15 == some (.load 0 1232 8) && w1932c.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w1932c.S0.mem 0 8 8 == .retAddr && loadSym w1932c.S0.mem 0 480 8 == .load 2 0 8 && loadSym w1932c.S0.mem
    0 488 8 == .load 2 8 8 && loadSym w1932c.S0.mem 0 496 8 == .load 2 16 8 && loadSym w1932c.S0.mem 0 504 8 ==
    .load 2 24 8 && loadSym w1932c.S0.mem 0 512 8 == .load 2 32 8 && loadSym w1932c.S0.mem 0 520 8 == .load 2 40 8
    && w1932c.S0.regions == [3392, 8, 48] && writesWithin w1932c.S0 [(0, 8, 16), (0, 480, 528)]) = true := by
  decide +kernel

/-- From 1946: the layout's three `Vec<Block>`s as slices (pointer, length) to frame 1184..1232, `push`'s also to
RBX and R12, `try_map(&frame 2256, &frame 1184)`. -/
def S1946c : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1946c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628, 1661, 1694, 1705, 1719, 1727,
    1731, 1790, 1799, 1804, 1809, 1820, 1901, 1923, 1932, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417,
    2451, 2517, 2547, 2657, 2714] 1946 S1946c

theorem w1946c_ok : (keeps w1946c.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1946c.S0.reg .rbx == some (.load 0 1240 8) && w1946c.S0.reg .r12 == some (.load 0 1248 8) && w1946c.S0.reg .rsi
    == some (.ptr 0 1184) && w1946c.S0.reg .rdi == some (.ptr 0 2256) && w1946c.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w1946c.S0.mem 0 8 8 == .retAddr && loadSym w1946c.S0.mem 0 1184 8 == .load 0 1240 8 && loadSym
    w1946c.S0.mem 0 1192 8 == .load 0 1248 8 && loadSym w1946c.S0.mem 0 1200 8 == .load 0 1264 8 && loadSym
    w1946c.S0.mem 0 1208 8 == .load 0 1272 8 && loadSym w1946c.S0.mem 0 1216 8 == .load 0 1288 8 && loadSym
    w1946c.S0.mem 0 1224 8 == .load 0 1296 8 && w1946c.S0.regions == [3392] && writesWithin w1946c.S0 [(0, 8, 16),
    (0, 1184, 1232)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1932
