module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the announced scalars' loop after `next_scalar` (102), at each iteration

`w102_j`: the walk from directive 102 with RBX the loop's offset `16 j`, so the scalar's store at `2240(%rsp,%rbx)`
is a frame store (the generated `w102` aliases it as a region over the frame). Leaf 0: the tag nonzero, the error
at 1628. For `j < 7` leaf 1: the scalar stored, back to 97. For `j = 7`: leaf 1 every high limb zero, `malloc(48)`;
leaves 2 to 9 a nonzero high limb (the eighth first), the error at 1628.
-/

namespace X86.Pilot.NewCall0CW102

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The start at iteration 0. -/
def S102_0 : SState := (init [3392] [(.rbx, .lit 0), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_0 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_0

theorem w102_0_ok : (keeps w102_0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_0.S0.reg .rbx == some
    (.lit 0) && w102_0.S0.reg .rsp == some (.ptr 0 16) && w102_0.S0.reg .r8 == some (.lit 2) && w102_0.S0.reg .r9 ==
    some (.load 0 424 8) && w102_0.S0.reg .r12 == some (.ptr 0 1232) && w102_0.S0.reg .r13 == some (.ptr 0 1247) &&
    w102_0.S0.reg .r14 == some (.load 0 432 8) && w102_0.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_0.S0.mem == [] && w102_0.S0.regions == [3392] && keeps w102_0.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_0.S1.reg .rax == some (.load 0 600 8) && w102_0.S1.reg .rbx == some (.lit 16) &&
    w102_0.S1.reg .rcx == some (.load 0 608 8) && w102_0.S1.reg .rsp == some (.ptr 0 16) && w102_0.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_0.S1.reg .r13 == some (.ptr 0 1247) && w102_0.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_0.S1.mem 0 2256 8 == .load 0 600 8 && loadSym w102_0.S1.mem 0 2264 8 == .load 0 608 8 &&
    writesWithin w102_0.S1 [(0, 2256, 2272)] && w102_0.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 1. -/
def S102_1 : SState := (init [3392] [(.rbx, .lit 16), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_1 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_1

theorem w102_1_ok : (keeps w102_1.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_1.S0.reg .rbx == some
    (.lit 16) && w102_1.S0.reg .rsp == some (.ptr 0 16) && w102_1.S0.reg .r8 == some (.lit 2) && w102_1.S0.reg .r9
    == some (.load 0 424 8) && w102_1.S0.reg .r12 == some (.ptr 0 1232) && w102_1.S0.reg .r13 == some (.ptr 0 1247)
    && w102_1.S0.reg .r14 == some (.load 0 432 8) && w102_1.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_1.S0.mem == [] && w102_1.S0.regions == [3392] && keeps w102_1.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_1.S1.reg .rax == some (.load 0 600 8) && w102_1.S1.reg .rbx == some (.lit 32) &&
    w102_1.S1.reg .rcx == some (.load 0 608 8) && w102_1.S1.reg .rsp == some (.ptr 0 16) && w102_1.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_1.S1.reg .r13 == some (.ptr 0 1247) && w102_1.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_1.S1.mem 0 2272 8 == .load 0 600 8 && loadSym w102_1.S1.mem 0 2280 8 == .load 0 608 8 &&
    writesWithin w102_1.S1 [(0, 2272, 2288)] && w102_1.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 2. -/
def S102_2 : SState := (init [3392] [(.rbx, .lit 32), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_2

theorem w102_2_ok : (keeps w102_2.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_2.S0.reg .rbx == some
    (.lit 32) && w102_2.S0.reg .rsp == some (.ptr 0 16) && w102_2.S0.reg .r8 == some (.lit 2) && w102_2.S0.reg .r9
    == some (.load 0 424 8) && w102_2.S0.reg .r12 == some (.ptr 0 1232) && w102_2.S0.reg .r13 == some (.ptr 0 1247)
    && w102_2.S0.reg .r14 == some (.load 0 432 8) && w102_2.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_2.S0.mem == [] && w102_2.S0.regions == [3392] && keeps w102_2.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_2.S1.reg .rax == some (.load 0 600 8) && w102_2.S1.reg .rbx == some (.lit 48) &&
    w102_2.S1.reg .rcx == some (.load 0 608 8) && w102_2.S1.reg .rsp == some (.ptr 0 16) && w102_2.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_2.S1.reg .r13 == some (.ptr 0 1247) && w102_2.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_2.S1.mem 0 2288 8 == .load 0 600 8 && loadSym w102_2.S1.mem 0 2296 8 == .load 0 608 8 &&
    writesWithin w102_2.S1 [(0, 2288, 2304)] && w102_2.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 3. -/
def S102_3 : SState := (init [3392] [(.rbx, .lit 48), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_3 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_3

theorem w102_3_ok : (keeps w102_3.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_3.S0.reg .rbx == some
    (.lit 48) && w102_3.S0.reg .rsp == some (.ptr 0 16) && w102_3.S0.reg .r8 == some (.lit 2) && w102_3.S0.reg .r9
    == some (.load 0 424 8) && w102_3.S0.reg .r12 == some (.ptr 0 1232) && w102_3.S0.reg .r13 == some (.ptr 0 1247)
    && w102_3.S0.reg .r14 == some (.load 0 432 8) && w102_3.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_3.S0.mem == [] && w102_3.S0.regions == [3392] && keeps w102_3.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_3.S1.reg .rax == some (.load 0 600 8) && w102_3.S1.reg .rbx == some (.lit 64) &&
    w102_3.S1.reg .rcx == some (.load 0 608 8) && w102_3.S1.reg .rsp == some (.ptr 0 16) && w102_3.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_3.S1.reg .r13 == some (.ptr 0 1247) && w102_3.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_3.S1.mem 0 2304 8 == .load 0 600 8 && loadSym w102_3.S1.mem 0 2312 8 == .load 0 608 8 &&
    writesWithin w102_3.S1 [(0, 2304, 2320)] && w102_3.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 4. -/
def S102_4 : SState := (init [3392] [(.rbx, .lit 64), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_4 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_4

theorem w102_4_ok : (keeps w102_4.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_4.S0.reg .rbx == some
    (.lit 64) && w102_4.S0.reg .rsp == some (.ptr 0 16) && w102_4.S0.reg .r8 == some (.lit 2) && w102_4.S0.reg .r9
    == some (.load 0 424 8) && w102_4.S0.reg .r12 == some (.ptr 0 1232) && w102_4.S0.reg .r13 == some (.ptr 0 1247)
    && w102_4.S0.reg .r14 == some (.load 0 432 8) && w102_4.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_4.S0.mem == [] && w102_4.S0.regions == [3392] && keeps w102_4.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_4.S1.reg .rax == some (.load 0 600 8) && w102_4.S1.reg .rbx == some (.lit 80) &&
    w102_4.S1.reg .rcx == some (.load 0 608 8) && w102_4.S1.reg .rsp == some (.ptr 0 16) && w102_4.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_4.S1.reg .r13 == some (.ptr 0 1247) && w102_4.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_4.S1.mem 0 2320 8 == .load 0 600 8 && loadSym w102_4.S1.mem 0 2328 8 == .load 0 608 8 &&
    writesWithin w102_4.S1 [(0, 2320, 2336)] && w102_4.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 5. -/
def S102_5 : SState := (init [3392] [(.rbx, .lit 80), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_5 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_5

theorem w102_5_ok : (keeps w102_5.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_5.S0.reg .rbx == some
    (.lit 80) && w102_5.S0.reg .rsp == some (.ptr 0 16) && w102_5.S0.reg .r8 == some (.lit 2) && w102_5.S0.reg .r9
    == some (.load 0 424 8) && w102_5.S0.reg .r12 == some (.ptr 0 1232) && w102_5.S0.reg .r13 == some (.ptr 0 1247)
    && w102_5.S0.reg .r14 == some (.load 0 432 8) && w102_5.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_5.S0.mem == [] && w102_5.S0.regions == [3392] && keeps w102_5.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_5.S1.reg .rax == some (.load 0 600 8) && w102_5.S1.reg .rbx == some (.lit 96) &&
    w102_5.S1.reg .rcx == some (.load 0 608 8) && w102_5.S1.reg .rsp == some (.ptr 0 16) && w102_5.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_5.S1.reg .r13 == some (.ptr 0 1247) && w102_5.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_5.S1.mem 0 2336 8 == .load 0 600 8 && loadSym w102_5.S1.mem 0 2344 8 == .load 0 608 8 &&
    writesWithin w102_5.S1 [(0, 2336, 2352)] && w102_5.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 6. -/
def S102_6 : SState := (init [3392] [(.rbx, .lit 96), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_6 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_6

theorem w102_6_ok : (keeps w102_6.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_6.S0.reg .rbx == some
    (.lit 96) && w102_6.S0.reg .rsp == some (.ptr 0 16) && w102_6.S0.reg .r8 == some (.lit 2) && w102_6.S0.reg .r9
    == some (.load 0 424 8) && w102_6.S0.reg .r12 == some (.ptr 0 1232) && w102_6.S0.reg .r13 == some (.ptr 0 1247)
    && w102_6.S0.reg .r14 == some (.load 0 432 8) && w102_6.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_6.S0.mem == [] && w102_6.S0.regions == [3392] && keeps w102_6.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r14] && w102_6.S1.reg .rax == some (.load 0 600 8) && w102_6.S1.reg .rbx == some (.lit 112) &&
    w102_6.S1.reg .rcx == some (.load 0 608 8) && w102_6.S1.reg .rsp == some (.ptr 0 16) && w102_6.S1.reg .r12 ==
    some (.ptr 0 1232) && w102_6.S1.reg .r13 == some (.ptr 0 1247) && w102_6.S1.reg .r15 == some (.ptr 0 592) &&
    loadSym w102_6.S1.mem 0 2352 8 == .load 0 600 8 && loadSym w102_6.S1.mem 0 2360 8 == .load 0 608 8 &&
    writesWithin w102_6.S1 [(0, 2352, 2368)] && w102_6.S1.regions == [3392]) = true := by
  decide +kernel

/-- The start at iteration 7. -/
def S102_7 : SState := (init [3392] [(.rbx, .lit 112), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w102_7 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 102 S102_7

theorem w102_7_ok : (keeps w102_7.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S0.reg .rbx == some
    (.lit 112) && w102_7.S0.reg .rsp == some (.ptr 0 16) && w102_7.S0.reg .r8 == some (.lit 2) && w102_7.S0.reg .r9
    == some (.load 0 424 8) && w102_7.S0.reg .r12 == some (.ptr 0 1232) && w102_7.S0.reg .r13 == some (.ptr 0 1247)
    && w102_7.S0.reg .r14 == some (.load 0 432 8) && w102_7.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w102_7.S0.mem == [] && w102_7.S0.regions == [3392] && keeps w102_7.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11,
    .r14] && w102_7.S1.reg .rax == some (.lit 136) && w102_7.S1.reg .rbx == some (.lit 128) && w102_7.S1.reg .rcx ==
    some (.load 0 608 8) && w102_7.S1.reg .rdi == some (.lit 48) && w102_7.S1.reg .rsp == some (.ptr 0 8) &&
    w102_7.S1.reg .r12 == some (.ptr 0 1232) && w102_7.S1.reg .r13 == some (.ptr 0 1247) && w102_7.S1.reg .r15 ==
    some (.load 0 2256 8) && loadSym w102_7.S1.mem 0 8 8 == .retAddr && loadSym w102_7.S1.mem 0 2368 8 == .load 0
    600 8 && loadSym w102_7.S1.mem 0 2376 8 == .load 0 608 8 && writesWithin w102_7.S1 [(0, 8, 16), (0, 2368, 2384)]
    && w102_7.S1.regions == [3392] && keeps w102_7.S2 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S2.reg .rbx ==
    some (.lit 128) && w102_7.S2.reg .rsp == some (.ptr 0 16) && w102_7.S2.reg .r8 == some (.lit 2) && w102_7.S2.reg
    .r9 == some (.load 0 424 8) && w102_7.S2.reg .r12 == some (.ptr 0 1232) && w102_7.S2.reg .r13 == some (.ptr 0
    1247) && w102_7.S2.reg .r14 == some (.load 0 432 8) && w102_7.S2.reg .r15 == some (.lit 18446744073709551615) &&
    w102_7.S2.reg .rax == some (.lit 136) && w102_7.S2.reg .rcx == some (.load 0 608 8) && writesWithin w102_7.S2
    [(0, 2368, 2384)] && w102_7.S2.regions == [3392] && keeps w102_7.S3 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] &&
    w102_7.S3.reg .rbx == some (.lit 128) && w102_7.S3.reg .rsp == some (.ptr 0 16) && w102_7.S3.reg .r8 == some
    (.lit 2) && w102_7.S3.reg .r9 == some (.load 0 424 8) && w102_7.S3.reg .r12 == some (.ptr 0 1232) &&
    w102_7.S3.reg .r13 == some (.ptr 0 1247) && w102_7.S3.reg .r14 == some (.load 0 432 8) && w102_7.S3.reg .r15 ==
    some (.lit 18446744073709551615) && w102_7.S3.reg .rax == some (.lit 120) && w102_7.S3.reg .rcx == some (.load 0
    608 8) && writesWithin w102_7.S3 [(0, 2368, 2384)] && w102_7.S3.regions == [3392] && keeps w102_7.S4 [.rdx,
    .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S4.reg .rbx == some (.lit 128) && w102_7.S4.reg .rsp == some (.ptr 0 16)
    && w102_7.S4.reg .r8 == some (.lit 2) && w102_7.S4.reg .r9 == some (.load 0 424 8) && w102_7.S4.reg .r12 == some
    (.ptr 0 1232) && w102_7.S4.reg .r13 == some (.ptr 0 1247) && w102_7.S4.reg .r14 == some (.load 0 432 8) &&
    w102_7.S4.reg .r15 == some (.lit 18446744073709551615) && w102_7.S4.reg .rax == some (.lit 104) && w102_7.S4.reg
    .rcx == some (.load 0 608 8) && writesWithin w102_7.S4 [(0, 2368, 2384)] && w102_7.S4.regions == [3392] && keeps
    w102_7.S5 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S5.reg .rbx == some (.lit 128) && w102_7.S5.reg .rsp ==
    some (.ptr 0 16) && w102_7.S5.reg .r8 == some (.lit 2) && w102_7.S5.reg .r9 == some (.load 0 424 8) &&
    w102_7.S5.reg .r12 == some (.ptr 0 1232) && w102_7.S5.reg .r13 == some (.ptr 0 1247) && w102_7.S5.reg .r14 ==
    some (.load 0 432 8) && w102_7.S5.reg .r15 == some (.lit 18446744073709551615) && w102_7.S5.reg .rax == some
    (.lit 88) && w102_7.S5.reg .rcx == some (.load 0 608 8) && writesWithin w102_7.S5 [(0, 2368, 2384)] &&
    w102_7.S5.regions == [3392] && keeps w102_7.S6 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S6.reg .rbx ==
    some (.lit 128) && w102_7.S6.reg .rsp == some (.ptr 0 16) && w102_7.S6.reg .r8 == some (.lit 2) && w102_7.S6.reg
    .r9 == some (.load 0 424 8) && w102_7.S6.reg .r12 == some (.ptr 0 1232) && w102_7.S6.reg .r13 == some (.ptr 0
    1247) && w102_7.S6.reg .r14 == some (.load 0 432 8) && w102_7.S6.reg .r15 == some (.lit 18446744073709551615) &&
    w102_7.S6.reg .rax == some (.lit 72) && w102_7.S6.reg .rcx == some (.load 0 608 8) && writesWithin w102_7.S6
    [(0, 2368, 2384)] && w102_7.S6.regions == [3392] && keeps w102_7.S7 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] &&
    w102_7.S7.reg .rbx == some (.lit 128) && w102_7.S7.reg .rsp == some (.ptr 0 16) && w102_7.S7.reg .r8 == some
    (.lit 2) && w102_7.S7.reg .r9 == some (.load 0 424 8) && w102_7.S7.reg .r12 == some (.ptr 0 1232) &&
    w102_7.S7.reg .r13 == some (.ptr 0 1247) && w102_7.S7.reg .r14 == some (.load 0 432 8) && w102_7.S7.reg .r15 ==
    some (.lit 18446744073709551615) && w102_7.S7.reg .rax == some (.lit 56) && w102_7.S7.reg .rcx == some (.load 0
    608 8) && writesWithin w102_7.S7 [(0, 2368, 2384)] && w102_7.S7.regions == [3392] && keeps w102_7.S8 [.rdx,
    .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S8.reg .rbx == some (.lit 128) && w102_7.S8.reg .rsp == some (.ptr 0 16)
    && w102_7.S8.reg .r8 == some (.lit 2) && w102_7.S8.reg .r9 == some (.load 0 424 8) && w102_7.S8.reg .r12 == some
    (.ptr 0 1232) && w102_7.S8.reg .r13 == some (.ptr 0 1247) && w102_7.S8.reg .r14 == some (.load 0 432 8) &&
    w102_7.S8.reg .r15 == some (.lit 18446744073709551615) && w102_7.S8.reg .rax == some (.lit 40) && w102_7.S8.reg
    .rcx == some (.load 0 608 8) && writesWithin w102_7.S8 [(0, 2368, 2384)] && w102_7.S8.regions == [3392] && keeps
    w102_7.S9 [.rdx, .rsi, .rdi, .rbp, .r10, .r11] && w102_7.S9.reg .rbx == some (.lit 128) && w102_7.S9.reg .rsp ==
    some (.ptr 0 16) && w102_7.S9.reg .r8 == some (.lit 2) && w102_7.S9.reg .r9 == some (.load 0 424 8) &&
    w102_7.S9.reg .r12 == some (.ptr 0 1232) && w102_7.S9.reg .r13 == some (.ptr 0 1247) && w102_7.S9.reg .r14 ==
    some (.load 0 432 8) && w102_7.S9.reg .r15 == some (.lit 18446744073709551615) && w102_7.S9.reg .rax == some
    (.lit 24) && w102_7.S9.reg .rcx == some (.load 0 608 8) && writesWithin w102_7.S9 [(0, 2368, 2384)] &&
    w102_7.S9.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW102
