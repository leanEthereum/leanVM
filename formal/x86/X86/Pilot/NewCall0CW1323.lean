module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the root's calls (1323, 1553, 1560)

`w1323c`: back from `skip_scalars(2)`, `Ok` to `grind_check(15)`, else to the heights' free (1615). `w1553c`: an
error to 1615, `Ok` to `skip_samples(stack_log)`. `w1560c`: `next_scalar` into frame 592. Written by
`scratchpad/nc0c/genw1323.py`.
-/

namespace X86.Pilot.NewCall0CW1323

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1323. -/
def S1323c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1323c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1323 S1323c

theorem w1323c_ok : (keeps w1323c.S0 [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1323c.S0.reg .rdi == some (.ptr 0 1232) && w1323c.S0.reg .rsp == some (.ptr 0 8) && w1323c.S0.reg .r13 == some
    (.ptr 0 1247) && w1323c.S0.reg .r14 == some (.ptr 0 1232) && loadSym w1323c.S0.mem 0 8 8 == .retAddr &&
    writesWithin w1323c.S0 [(0, 8, 16)] && w1323c.S0.regions == [3392] && w1323c.S0.reg .rsi == some (.lit 15) &&
    keeps w1323c.S1 [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15, .rsi] && w1323c.S1.reg .rdi ==
    some (.load 0 32 8) && w1323c.S1.reg .rsp == some (.ptr 0 16) && w1323c.S1.reg .r13 == some (.ptr 0 1247) &&
    w1323c.S1.reg .r14 == some (.ptr 0 1232) && w1323c.S1.mem == [] && w1323c.S1.regions == [3392]) = true := by
  decide +kernel

/-- From 1553. -/
def S1553c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1553c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1553 S1553c

theorem w1553c_ok : (keeps w1553c.S0 [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1553c.S0.reg .rdi == some (.load 0 32 8) && w1553c.S0.reg .rsp == some (.ptr 0 16) && w1553c.S0.reg .r13 ==
    some (.ptr 0 1247) && w1553c.S0.reg .r14 == some (.ptr 0 1232) && w1553c.S0.mem == [] && w1553c.S0.regions ==
    [3392] && w1553c.S0.reg .rsi == some (.load 0 48 8) && keeps w1553c.S1 [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9,
    .r10, .r11, .r12, .r15] && w1553c.S1.reg .rdi == some (.ptr 0 1232) && w1553c.S1.reg .rsp == some (.ptr 0 8) &&
    w1553c.S1.reg .r13 == some (.ptr 0 1247) && w1553c.S1.reg .r14 == some (.ptr 0 1232) && loadSym w1553c.S1.mem 0
    8 8 == .retAddr && writesWithin w1553c.S1 [(0, 8, 16)] && w1553c.S1.regions == [3392] && w1553c.S1.reg .rsi ==
    some (.load 0 48 8)) = true := by
  decide +kernel

/-- From 1560. -/
def S1560c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1560c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1560 S1560c

theorem w1560c_ok : (keeps w1560c.S0 [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1560c.S0.reg .rdi == some (.ptr 0 592) && w1560c.S0.reg .rsp == some (.ptr 0 8) && w1560c.S0.reg .r13 == some
    (.ptr 0 1247) && w1560c.S0.reg .r14 == some (.ptr 0 1232) && loadSym w1560c.S0.mem 0 8 8 == .retAddr &&
    writesWithin w1560c.S0 [(0, 8, 16)] && w1560c.S0.regions == [3392] && w1560c.S0.reg .rsi == some (.ptr 0 1232))
    = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1323
