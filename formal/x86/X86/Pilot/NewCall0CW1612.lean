module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's prefix (1612, 1649, 1652)

`w1612c`: back from `grind_check`, an error to the heights' free (1615), else `skip_samples(17)`. `w1649c`:
`skip_scalars(2)`. `w1652c`: an error to the heights' free (RBP one); else the layers' point (frame 480 to 504)
empty, the depth (frame 80) in R14, and below two rows `skip_scalars(5)`, else the layers' loop (1661).
-/

namespace X86.Pilot.NewCall0CW1612

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- From 1612. -/
def S1612c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1612c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1612 S1612c

theorem w1612c_ok : (keeps w1612c.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1612c.S0.reg .rsi == some (.lit 17) && w1612c.S0.reg .rsp == some (.ptr 0 8) && w1612c.S0.reg .r13 == some
    (.ptr 0 1247) && w1612c.S0.reg .r14 == some (.ptr 0 1232) && w1612c.S0.regions == [3392] && loadSym
    w1612c.S0.mem 0 8 8 == .retAddr && writesWithin w1612c.S0 [(0, 8, 16)] && w1612c.S0.reg .rdi == some (.ptr 0
    1232) && keeps w1612c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w1612c.S1.reg
    .rdi == some (.load 0 32 8) && w1612c.S1.mem == [] && w1612c.S1.reg .rsp == some (.ptr 0 16) && w1612c.S1.reg
    .r13 == some (.ptr 0 1247) && w1612c.S1.reg .r14 == some (.ptr 0 1232) && w1612c.S1.regions == [3392]) = true :=
    by
  decide +kernel

/-- From 1649. -/
def S1649c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1649c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1649 S1649c

theorem w1649c_ok : (keeps w1649c.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1649c.S0.reg .rsi == some (.lit 2) && w1649c.S0.reg .rsp == some (.ptr 0 8) && w1649c.S0.reg .r13 == some (.ptr
    0 1247) && w1649c.S0.reg .r14 == some (.ptr 0 1232) && w1649c.S0.regions == [3392] && loadSym w1649c.S0.mem 0 8
    8 == .retAddr && writesWithin w1649c.S0 [(0, 8, 16)] && w1649c.S0.reg .rdi == some (.ptr 0 1232)) = true := by
  decide +kernel

/-- From 1652. -/
def S1652c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1652c := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1652 S1652c

theorem w1652c_ok : (keeps w1652c.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1652c.S0.reg .rdi == some (.load 0 32 8) && w1652c.S0.reg .rbp == some (.lit 1) && w1652c.S0.mem == [] &&
    w1652c.S0.reg .rsp == some (.ptr 0 16) && w1652c.S0.reg .r13 == some (.ptr 0 1247) && w1652c.S0.reg .r14 == some
    (.ptr 0 1232) && w1652c.S0.regions == [3392] && keeps w1652c.S1 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r15] && w1652c.S1.reg .rax == some (.lit 0) && w1652c.S1.reg .rsi == some (.lit 5) && w1652c.S1.reg .r14
    == some (.load 0 80 8) && w1652c.S1.reg .rsp == some (.ptr 0 8) && w1652c.S1.reg .r13 == some (.ptr 0 1247) &&
    w1652c.S1.regions == [3392] && loadSym w1652c.S1.mem 0 8 8 == .retAddr && writesWithin w1652c.S1 [(0, 8, 16),
    (0, 480, 504)] && w1652c.S1.reg .rdi == some (.ptr 0 1232) && keeps w1652c.S2 [.rbx, .rcx, .rdx, .rsi, .rdi,
    .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w1652c.S2.reg .rax == some (.lit 0) && w1652c.S2.reg .r14 == some
    (.load 0 80 8) && w1652c.S2.reg .rsp == some (.ptr 0 16) && w1652c.S2.reg .r13 == some (.ptr 0 1247) &&
    w1652c.S2.regions == [3392] && loadSym w1652c.S2.mem 0 480 8 == .lit 0 && loadSym w1652c.S2.mem 0 488 8 == .lit
    8 && loadSym w1652c.S2.mem 0 496 8 == .lit 0 && writesWithin w1652c.S2 [(0, 480, 504)]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1612
