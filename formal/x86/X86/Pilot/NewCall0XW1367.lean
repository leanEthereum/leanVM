module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`'s path node (1367) through its select

The generated `w1367` stops at 1378, a load through `cmov`'s select of the sibling or the frame copy. `w1367a`: from
1367 to 1378, the node copied to frame 592, RAX and RCX the select (`cB` the bit's test). `w1367b`, `w1367c`: from
1378 to the call of `th` with the select decided (the bit clear, set), the sibling region 1: the two nodes copied to
2256 in order, the tweak at 480.
-/

namespace X86.Pilot.NewCall0XW1367

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The `n` bytes from `o` in region `r` are `v`'s. -/
def wrN (S : SState) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun j => findWrite r (o + j) S.mem == some (v, j)

/-- The select's test: bit `lv - 1` of the leaf index clear. -/
def cB : SBool := .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.bin .add .W64 (.reg .rbx)
  (.lit 18446744073709551615)))) (.reg .r15)) (.lit 0)

/-- The cuts. -/
def cuts : List Nat := [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895, 917, 1038,
  1067, 1092, 1218, 1296, 1367, 1378, 1482, 1496, 1524, 1572, 1628, 1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122,
  2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657, 2714]

def S1367a : SState :=
  (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rdi, .ptr 0 394), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1367a := run code jumps cuts 1367 S1367a

theorem w1367a_ok : (keeps w1367a.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1367a.S0.reg .rax == some (.ite cB (.ptr 0 592) (.reg .r14)) &&
    w1367a.S0.reg .rcx == some (.ite cB (.reg .r14) (.ptr 0 592)) &&
    w1367a.S0.reg .rdi == some (.ptr 0 394) && w1367a.S0.reg .rsp == some (.ptr 0 16) &&
    w1367a.S0.reg .r12 == some (.ptr 0 1232) && w1367a.S0.reg .r13 == some (.ptr 0 1247) &&
    NewCall0XCopy.copyX w1367a.S0.mem 0 592 0 394 16 && writesWithin w1367a.S0 [(0, 592, 608)] &&
    w1367a.S0.regions == [3392]) = true := by
  decide +kernel

/-- From 1378, RAX at `a`, RCX at `c`. -/
def S1378 (a c : Sym) : SState :=
  (init [3392, 16] [(.rax, a), (.rcx, c), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rdi, .ptr 0 394),
    (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w1367b := run code jumps cuts 1378 (S1378 (.ptr 0 592) (.ptr 1 0))
sym_walk w1367c := run code jumps cuts 1378 (S1378 (.ptr 1 0) (.ptr 0 592))

/-- A walk from 1378 to the call: the registers and the tweak. -/
def callOk (S : SState) : Bool :=
  keeps S [.rbx, .rbp, .r9, .r10, .r11, .r14, .r15] && S.reg .rcx == some (.ptr 0 2256) &&
    S.reg .rdx == some (.ptr 0 480) && S.reg .rsi == some (.reg .rbp) && S.reg .rdi == some (.ptr 0 394) &&
    S.reg .rsp == some (.ptr 0 8) && S.reg .r8 == some (.lit 32) && S.reg .r12 == some (.ptr 0 1232) &&
    S.reg .r13 == some (.ptr 0 1247) && wrN S 0 480 4 (.un .trunc .W32 (.reg .rbx)) &&
    wrN S 0 484 4 (.un .trunc .W32 (.bin .shr .W64 (.reg .r15) (.reg .rbx))) && wrN S 0 488 2 (.lit 3) &&
    writesWithin S [(0, 8, 16), (0, 480, 490), (0, 2256, 2288)] && S.regions == [3392, 16]

theorem w1367b_ok : (callOk w1367b.S0 && NewCall0XCopy.copyX w1367b.S0.mem 0 2256 0 592 16 &&
    NewCall0XCopy.copyX w1367b.S0.mem 0 2272 1 0 16) = true := by
  decide +kernel

theorem w1367c_ok : (callOk w1367c.S0 && NewCall0XCopy.copyX w1367c.S0.mem 0 2256 1 0 16 &&
    NewCall0XCopy.copyX w1367c.S0.mem 0 2272 0 592 16) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW1367
