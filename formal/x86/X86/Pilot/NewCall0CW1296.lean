module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the heights (1267), the stack's words (1296) and the heights' free (1615)

`w1267c`: from `__rust_alloc(48, 8)`'s return, region 1 the rows' block (RBX), region 2 the heights' (RAX): leaf
0 the null block (`ud2`), leaf 1 each height `max(64 - lzcnt(rows[k] - 1, saturated), floors[k])` stored, the sum
started, to 1296. `w1296_c`: the stack words' loop at iteration `c`, region 1 the heights' block (RDI), region 2
the stacked widths' table: for `c < 5` back to 1296; for `c = 5` leaf 0 `stack_log` outside 16 to 30, to 1615;
leaf 1 `skip_scalars(2)`. `w1615`: `free` of the heights. The values as `lcS`, `mxS`, ... Written by
`scratchpad/nc0c/genw1296.py`.
-/

namespace X86.Pilot.NewCall0CW1296

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- `64 - lzcnt(x - 1, saturated)`. -/
def lcS (X : Sym) : Sym := .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.ite (.not (.cmp .ult .W64 X (.lit 1)))
  (.bin .sub .W64 X (.lit 1)) (.lit 0)))

/-- `max(a, f)` by `cmovbe`. -/
def mxS (A F : Sym) : Sym := .ite (.or (.cmp .ult .W64 A F) (.cmp .eq .W64 A F)) F A

/-- `max(a, f) + 6`, the add pushed into the select. -/
def mx6S (A F : Sym) : Sym :=
  .ite (.or (.cmp .ult .W64 A F) (.cmp .eq .W64 A F)) (.bin .add .W64 F (.lit 6)) (.bin .add .W64 A (.lit 6))

/-- Height `k`: row `k` (region 1), floor `k` (the frame's copy at 624). -/
def htS (k : Nat) : Sym := mxS (lcS (.load 1 (8 * k) 8)) (.load 0 (624 + 8 * k) 8)

/-- The sum's start: `3 << log_memory`, `1 << log_bytecode`, `1 << (heights[5] + 6)`. -/
def raxS0 : Sym := .bin .add .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 3) (.reg .r15))
  (.bin .shl .W64 (.reg .rbp) (.reg .r12))) (.bin .shl .W64 (.reg .rbp) (.un .trunc .W32 (mx6S (lcS (.load 1 40 8))
  (.load 0 664 8))))

/-- The loop's term at offset `o`: the table's word shifted by the height's low byte. -/
def shS (o : Nat) : Sym := .bin .shl .W64 (.load 2 o 8) (.bin .merge .W8 (.reg .rdx) (.un .trunc .W8 (.load 1 o 1)))

/-- The sum after the term at offset `o`. -/
def accS (o : Nat) : Sym := .bin .add .W64 (shS o) (.reg .rax)

/-- `stack_log`: `max(16, 64 - lzcnt(x - 1))` by `cmovb` below 17. -/
def slS (X : Sym) : Sym := .ite (.cmp .ult .W64 (lcS X) (.lit 17)) (.lit 16) (lcS X)

/-- `stack_log - 16`, the add pushed into the select, as 32 bits. -/
def eS (X : Sym) : Sym := .un .trunc .W32 (.ite (.cmp .ult .W64 (lcS X) (.lit 17))
  (.bin .add .W64 (.lit 16) (.lit 18446744073709551600)) (.bin .add .W64 (lcS X) (.lit 18446744073709551600)))

/-- The range check's JA: `stack_log - 16 > 14` (32 bits). -/
def ckS (X : Sym) : SBool := .and (.not (.cmp .ult .W32 (eS X) (.lit 14))) (.not (.cmp .eq .W32 (eS X) (.lit 14)))

/-- From `__rust_alloc`'s return. -/
def S1267c : SState := (((init [3392, 48, 48] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.reg .rbx) 1 0).withAlias (.reg .rax) 2 0

sym_walk w1267c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089,
    2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714] 1267 S1267c

theorem w1267c_ok : (keeps w1267c.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1267c.S1.reg .rcx ==
    some (.lit 0) && w1267c.S1.reg .rdi == some (.reg .rax) && w1267c.S1.reg .rsp == some (.ptr 0 16) &&
    w1267c.S1.reg .r13 == some (.ptr 0 1247) && w1267c.S1.reg .rax == some raxS0 && w1267c.S1.reg .rsi == some (htS
    5) && loadSym w1267c.S1.mem 2 0 8 == htS 0 && loadSym w1267c.S1.mem 2 8 8 == htS 1 && loadSym w1267c.S1.mem 2 16
    8 == htS 2 && loadSym w1267c.S1.mem 2 24 8 == htS 3 && loadSym w1267c.S1.mem 2 32 8 == htS 4 && loadSym
    w1267c.S1.mem 2 40 8 == htS 5 && loadSym w1267c.S1.mem 0 64 8 == .reg .r15 && writesWithin w1267c.S1 [(0, 64,
    72), (2, 0, 48)] && w1267c.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 0. -/
def S1296_0 : SState := ((init [3392, 48, 48] [(.rcx, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_0 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_0

theorem w1296_0_ok : (keeps w1296_0.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_0.S0.reg .rax == some (accS 0) && w1296_0.S0.reg .rcx == some (.lit 8) && w1296_0.S0.reg .rsp == some
    (.ptr 0 16) && w1296_0.S0.reg .r13 == some (.ptr 0 1247) && w1296_0.S0.mem == [] && w1296_0.S0.regions == [3392,
    48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 1. -/
def S1296_1 : SState := ((init [3392, 48, 48] [(.rcx, .lit 8), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_1 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_1

theorem w1296_1_ok : (keeps w1296_1.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_1.S0.reg .rax == some (accS 8) && w1296_1.S0.reg .rcx == some (.lit 16) && w1296_1.S0.reg .rsp == some
    (.ptr 0 16) && w1296_1.S0.reg .r13 == some (.ptr 0 1247) && w1296_1.S0.mem == [] && w1296_1.S0.regions == [3392,
    48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 2. -/
def S1296_2 : SState := ((init [3392, 48, 48] [(.rcx, .lit 16), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_2

theorem w1296_2_ok : (keeps w1296_2.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_2.S0.reg .rax == some (accS 16) && w1296_2.S0.reg .rcx == some (.lit 24) && w1296_2.S0.reg .rsp == some
    (.ptr 0 16) && w1296_2.S0.reg .r13 == some (.ptr 0 1247) && w1296_2.S0.mem == [] && w1296_2.S0.regions == [3392,
    48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 3. -/
def S1296_3 : SState := ((init [3392, 48, 48] [(.rcx, .lit 24), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_3 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_3

theorem w1296_3_ok : (keeps w1296_3.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_3.S0.reg .rax == some (accS 24) && w1296_3.S0.reg .rcx == some (.lit 32) && w1296_3.S0.reg .rsp == some
    (.ptr 0 16) && w1296_3.S0.reg .r13 == some (.ptr 0 1247) && w1296_3.S0.mem == [] && w1296_3.S0.regions == [3392,
    48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 4. -/
def S1296_4 : SState := ((init [3392, 48, 48] [(.rcx, .lit 32), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_4 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_4

theorem w1296_4_ok : (keeps w1296_4.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_4.S0.reg .rax == some (accS 32) && w1296_4.S0.reg .rcx == some (.lit 40) && w1296_4.S0.reg .rsp == some
    (.ptr 0 16) && w1296_4.S0.reg .r13 == some (.ptr 0 1247) && w1296_4.S0.mem == [] && w1296_4.S0.regions == [3392,
    48, 48]) = true := by
  decide +kernel

/-- The loop's start at iteration 5. -/
def S1296_5 : SState := ((init [3392, 48, 48] [(.rcx, .lit 40), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1296_5 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1296 S1296_5

theorem w1296_5_ok : (keeps w1296_5.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1296_5.S0.reg .rsp == some (.ptr 0 16) && w1296_5.S0.reg .r13 == some (.ptr 0 1247) && w1296_5.S0.mem == [] &&
    w1296_5.S0.regions == [3392, 48, 48] && keeps w1296_5.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1296_5.S1.reg .rcx == some (slS (accS 40)) && w1296_5.S1.reg .rsi == some (.lit 2) && w1296_5.S1.reg .rdi ==
    some (.ptr 0 1232) && w1296_5.S1.reg .rsp == some (.ptr 0 8) && w1296_5.S1.reg .r13 == some (.ptr 0 1247) &&
    w1296_5.S1.reg .r14 == some (.ptr 0 1232) && loadSym w1296_5.S1.mem 0 8 8 == .retAddr && loadSym w1296_5.S1.mem
    0 32 8 == .reg .rdi && loadSym w1296_5.S1.mem 0 48 8 == slS (accS 40) && loadSym w1296_5.S1.mem 0 96 8 == .reg
    .rsi && writesWithin w1296_5.S1 [(0, 8, 16), (0, 32, 40), (0, 48, 56), (0, 96, 104)] && w1296_5.S1.regions ==
    [3392, 48, 48]) = true := by
  decide +kernel

/-- At the heights' `free`. -/
def S1615 : SState := (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1615 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1615 S1615

theorem w1615_ok : (keeps w1615.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14,
    .r15] && w1615.S0.reg .rsp == some (.ptr 0 8) && w1615.S0.reg .r13 == some (.ptr 0 1247) && loadSym w1615.S0.mem
    0 8 8 == .retAddr && writesWithin w1615.S0 [(0, 8, 16)] && w1615.S0.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1296
