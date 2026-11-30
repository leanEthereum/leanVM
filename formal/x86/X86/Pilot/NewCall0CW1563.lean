module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the OOD scalar's tag (1563) and the bus's rows (1572)

`w1563c`: back from `next_scalar`, its tag nonzero to the heights' free (1615), else the bus's rows started
(`r15S`: `(1 << log_memory) + (1 << log_bytecode) + 1`), to the rows' loop. `w1572_c`: the loop at iteration
`c < 5`, region 1 the heights (RDI), region 2 the push blocks' table: `push_blocks[c] << heights[c]` added
(`acc2S`). Written by `scratchpad/nc0c/genw1563.py`.
-/

namespace X86.Pilot.NewCall0CW1563

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The bus's rows before the tables. -/
def r15S : Sym := .bin .add .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.load 0 64 8))
  (.bin .shl .W64 (.reg .rbp) (.reg .r12))) (.lit 1)

/-- The rows after the term at offset `o`. -/
def acc2S (o : Nat) : Sym := .bin .add .W64 (.bin .shl .W64 (.load 2 o 8) (.bin .merge .W8 (.reg .rcx)
  (.un .trunc .W8 (.load 1 o 1)))) (.reg .r15)

/-- From 1563. -/
def S1563c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1563c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1563 S1563c

theorem w1563c_ok : (keeps w1563c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1563c.S0.reg .rdi == some (.load 0 32 8) && w1563c.S0.reg .rsp == some (.ptr 0 16) && w1563c.S0.reg .r13 ==
    some (.ptr 0 1247) && w1563c.S0.reg .r14 == some (.ptr 0 1232) && w1563c.S0.mem == [] && w1563c.S0.regions ==
    [3392] && keeps w1563c.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1563c.S1.reg .rax == some
    (.lit 0) && w1563c.S1.reg .rdi == some (.load 0 32 8) && w1563c.S1.reg .rsp == some (.ptr 0 16) && w1563c.S1.reg
    .r13 == some (.ptr 0 1247) && w1563c.S1.reg .r14 == some (.ptr 0 1232) && w1563c.S1.reg .r15 == some r15S &&
    w1563c.S1.mem == [] && w1563c.S1.regions == [3392]) = true := by
  decide +kernel

/-- The rows' loop at iteration 0. -/
def S1572_0 : SState := ((init [3392, 48, 48] [(.rax, .lit 0), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr
    0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_0 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_0

theorem w1572_0_ok : (keeps w1572_0.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_0.S0.reg
    .rax == some (.lit 8) && w1572_0.S0.reg .r15 == some (acc2S 0) && w1572_0.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_0.S0.reg .r13 == some (.ptr 0 1247) && w1572_0.S0.reg .r14 == some (.ptr 0 1232) && w1572_0.S0.mem == []
    && w1572_0.S0.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The rows' loop at iteration 1. -/
def S1572_1 : SState := ((init [3392, 48, 48] [(.rax, .lit 8), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr
    0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_1 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_1

theorem w1572_1_ok : (keeps w1572_1.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_1.S0.reg
    .rax == some (.lit 16) && w1572_1.S0.reg .r15 == some (acc2S 8) && w1572_1.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_1.S0.reg .r13 == some (.ptr 0 1247) && w1572_1.S0.reg .r14 == some (.ptr 0 1232) && w1572_1.S0.mem == []
    && w1572_1.S0.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The rows' loop at iteration 2. -/
def S1572_2 : SState := ((init [3392, 48, 48] [(.rax, .lit 16), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_2 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_2

theorem w1572_2_ok : (keeps w1572_2.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_2.S0.reg
    .rax == some (.lit 24) && w1572_2.S0.reg .r15 == some (acc2S 16) && w1572_2.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_2.S0.reg .r13 == some (.ptr 0 1247) && w1572_2.S0.reg .r14 == some (.ptr 0 1232) && w1572_2.S0.mem == []
    && w1572_2.S0.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The rows' loop at iteration 3. -/
def S1572_3 : SState := ((init [3392, 48, 48] [(.rax, .lit 24), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_3 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_3

theorem w1572_3_ok : (keeps w1572_3.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_3.S0.reg
    .rax == some (.lit 32) && w1572_3.S0.reg .r15 == some (acc2S 24) && w1572_3.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_3.S0.reg .r13 == some (.ptr 0 1247) && w1572_3.S0.reg .r14 == some (.ptr 0 1232) && w1572_3.S0.mem == []
    && w1572_3.S0.regions == [3392, 48, 48]) = true := by
  decide +kernel

/-- The rows' loop at iteration 4. -/
def S1572_4 : SState := ((init [3392, 48, 48] [(.rax, .lit 32), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_4 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_4

theorem w1572_4_ok : (keeps w1572_4.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_4.S0.reg
    .rax == some (.lit 40) && w1572_4.S0.reg .r15 == some (acc2S 32) && w1572_4.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_4.S0.reg .r13 == some (.ptr 0 1247) && w1572_4.S0.reg .r14 == some (.ptr 0 1232) && w1572_4.S0.mem == []
    && w1572_4.S0.regions == [3392, 48, 48]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1563
