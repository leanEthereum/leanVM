module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the rows' bound loop (1218), at each iteration

`w1218_c`: the walk from directive 1218 with RCX the loop's offset `8 c`, region 1 the rows' block at RBX and
region 2 the floors' table, so no walk reads past the block. For `c < 6`: leaf 0 the row below `2 ^ 30 + 1`, back
to 1218; leaf 1 above, `free` of the block. For `c = 6` (also cut at 1617): leaf 0 `log_bytecode` outside 4 to 34,
to 1617 (the block's `free`); leaf 1 the heights' iterator in the frame, `__rust_alloc(48, 8)`. Written by
`scratchpad/nc0c/genw1218.py`.
-/

namespace X86.Pilot.NewCall0CW1218

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The start at iteration 0. -/
def S1218_0 : SState := ((init [3392, 48, 48] [(.rcx, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_0 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_0

theorem w1218_0_ok : (keeps w1218_0.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_0.S0.reg .rcx == some (.lit 8) && w1218_0.S0.reg .rsp == some (.ptr 0 16) && w1218_0.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_0.S0.mem == [] && w1218_0.S0.regions == [3392, 48, 48] && keeps w1218_0.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_0.S1.reg .rcx == some (.lit 8) &&
    w1218_0.S1.reg .rdi == some (.reg .rbx) && w1218_0.S1.reg .rsp == some (.ptr 0 8) && w1218_0.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_0.S1.mem 0 8 8 == .retAddr && writesWithin w1218_0.S1 [(0, 8, 16)] &&
    w1218_0.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 1. -/
def S1218_1 : SState := ((init [3392, 48, 48] [(.rcx, .lit 8), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_1 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_1

theorem w1218_1_ok : (keeps w1218_1.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_1.S0.reg .rcx == some (.lit 16) && w1218_1.S0.reg .rsp == some (.ptr 0 16) && w1218_1.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_1.S0.mem == [] && w1218_1.S0.regions == [3392, 48, 48] && keeps w1218_1.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_1.S1.reg .rcx == some (.lit 16) &&
    w1218_1.S1.reg .rdi == some (.reg .rbx) && w1218_1.S1.reg .rsp == some (.ptr 0 8) && w1218_1.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_1.S1.mem 0 8 8 == .retAddr && writesWithin w1218_1.S1 [(0, 8, 16)] &&
    w1218_1.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 2. -/
def S1218_2 : SState := ((init [3392, 48, 48] [(.rcx, .lit 16), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_2

theorem w1218_2_ok : (keeps w1218_2.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_2.S0.reg .rcx == some (.lit 24) && w1218_2.S0.reg .rsp == some (.ptr 0 16) && w1218_2.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_2.S0.mem == [] && w1218_2.S0.regions == [3392, 48, 48] && keeps w1218_2.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_2.S1.reg .rcx == some (.lit 24) &&
    w1218_2.S1.reg .rdi == some (.reg .rbx) && w1218_2.S1.reg .rsp == some (.ptr 0 8) && w1218_2.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_2.S1.mem 0 8 8 == .retAddr && writesWithin w1218_2.S1 [(0, 8, 16)] &&
    w1218_2.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 3. -/
def S1218_3 : SState := ((init [3392, 48, 48] [(.rcx, .lit 24), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_3 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_3

theorem w1218_3_ok : (keeps w1218_3.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_3.S0.reg .rcx == some (.lit 32) && w1218_3.S0.reg .rsp == some (.ptr 0 16) && w1218_3.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_3.S0.mem == [] && w1218_3.S0.regions == [3392, 48, 48] && keeps w1218_3.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_3.S1.reg .rcx == some (.lit 32) &&
    w1218_3.S1.reg .rdi == some (.reg .rbx) && w1218_3.S1.reg .rsp == some (.ptr 0 8) && w1218_3.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_3.S1.mem 0 8 8 == .retAddr && writesWithin w1218_3.S1 [(0, 8, 16)] &&
    w1218_3.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 4. -/
def S1218_4 : SState := ((init [3392, 48, 48] [(.rcx, .lit 32), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_4 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_4

theorem w1218_4_ok : (keeps w1218_4.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_4.S0.reg .rcx == some (.lit 40) && w1218_4.S0.reg .rsp == some (.ptr 0 16) && w1218_4.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_4.S0.mem == [] && w1218_4.S0.regions == [3392, 48, 48] && keeps w1218_4.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_4.S1.reg .rcx == some (.lit 40) &&
    w1218_4.S1.reg .rdi == some (.reg .rbx) && w1218_4.S1.reg .rsp == some (.ptr 0 8) && w1218_4.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_4.S1.mem 0 8 8 == .retAddr && writesWithin w1218_4.S1 [(0, 8, 16)] &&
    w1218_4.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 5. -/
def S1218_5 : SState := ((init [3392, 48, 48] [(.rcx, .lit 40), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_5 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1218 S1218_5

theorem w1218_5_ok : (keeps w1218_5.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
    && w1218_5.S0.reg .rcx == some (.lit 48) && w1218_5.S0.reg .rsp == some (.ptr 0 16) && w1218_5.S0.reg .r13 ==
    some (.ptr 0 1247) && w1218_5.S0.mem == [] && w1218_5.S0.regions == [3392, 48, 48] && keeps w1218_5.S1 [.rax,
    .rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1218_5.S1.reg .rcx == some (.lit 48) &&
    w1218_5.S1.reg .rdi == some (.reg .rbx) && w1218_5.S1.reg .rsp == some (.ptr 0 8) && w1218_5.S1.reg .r13 == some
    (.ptr 0 1247) && loadSym w1218_5.S1.mem 0 8 8 == .retAddr && writesWithin w1218_5.S1 [(0, 8, 16)] &&
    w1218_5.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The start at iteration 6. -/
def S1218_6 : SState := ((init [3392, 48, 48] [(.rcx, .lit 48), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]).withAlign 0 4).withAlias (.reg .rbx) 1 0

sym_walk w1218_6 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1617, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1218 S1218_6

theorem w1218_6_ok : (keeps w1218_6.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1218_6.S0.reg .rcx == some (.lit 48) && w1218_6.S0.reg .rsp == some (.ptr 0 16) && w1218_6.S0.reg .r12 == some
    (.bin .add .W64 (.lit 18446744073709551612) (.reg .r12)) && w1218_6.S0.reg .r13 == some (.ptr 0 1247) &&
    w1218_6.S0.mem == [] && w1218_6.S0.regions == [3392, 48, 48] && keeps w1218_6.S1 [.rax, .rbx, .rdx, .rbp, .r8,
    .r9, .r10, .r11, .r14, .r15] && w1218_6.S1.reg .rcx == some (.ptr 0 600) && w1218_6.S1.reg .rsi == some (.lit 8)
    && w1218_6.S1.reg .rdi == some (.lit 48) && w1218_6.S1.reg .rsp == some (.ptr 0 8) && w1218_6.S1.reg .r12 ==
    some (.bin .add .W64 (.lit 18446744073709551612) (.reg .r12)) && w1218_6.S1.reg .r13 == some (.ptr 0 1247) &&
    loadSym w1218_6.S1.mem 0 8 8 == .retAddr && loadSym w1218_6.S1.mem 0 624 8 == .load 2 0 8 && loadSym
    w1218_6.S1.mem 0 632 8 == .load 2 8 8 && loadSym w1218_6.S1.mem 0 640 8 == .load 2 16 8 && loadSym
    w1218_6.S1.mem 0 648 8 == .load 2 24 8 && loadSym w1218_6.S1.mem 0 656 8 == .load 2 32 8 && loadSym
    w1218_6.S1.mem 0 664 8 == .load 2 40 8 && loadSym w1218_6.S1.mem 0 592 8 == .reg .rbx && loadSym w1218_6.S1.mem
    0 600 8 == .reg .rax && loadSym w1218_6.S1.mem 0 608 8 == .lit 0 && loadSym w1218_6.S1.mem 0 616 8 == .lit 6 &&
    loadSym w1218_6.S1.mem 0 672 8 == .lit 0 && loadSym w1218_6.S1.mem 0 680 8 == .lit 0 && loadSym w1218_6.S1.mem 0
    72 8 == .reg .rdx && writesWithin w1218_6.S1 [(0, 8, 16), (0, 72, 80), (0, 592, 688)] && w1218_6.S1.regions ==
    [3392, 48, 48]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1218
