module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XW1367
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW1367

/-!
# `New_call`'s head to the index loop on the leanXMSS arm (42 to 153)

Cut after each load through a pointer, so a walk knows the frame and one object the closure points to (region 1,
aliased to the pointer): `w42` (the children's count `*cw 0`: to the child arm at 49, or 123), `w123` (`*cw 48`: to
the leanSPHINCS arm at 492, or 128), `w128` (`*cw 64`, the raw order's header), `w129` (that header: its length's
check, to the panic at 2736, or its pointer), `w132` (the raw order's entry), `w134` (the signatures' header: its
length's check, the tuple's address at frame 32), `w140` (the tuple's leaf index at frame 40, the two vectors' empty
headers at 840 and 864, the loop's registers).
-/

namespace X86.Pilot.NewCall0XW42

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := 49 :: 123 :: 128 :: 129 :: 132 :: 134 :: 140 :: 492 :: 2736 :: NewCall0XW1367.cuts

/-- From a cut, region 1 the `n` bytes at the address `x`. -/
def J (n : Nat) (x : Sym) : SState := ((init [3392, n] [(.rsp, .ptr 0 16)]).withAlias x 1 0).withAlign 0 4

sym_walk w42 := run code jumps cuts 42 (J 8 (.load 0 1160 8))

theorem w42_ok : (w42.S0.reg .rax == some (.bin .sub .W64 (.reg .rsi) (.load 1 0 8)) &&
    w42.S0.reg .rcx == some (.load 0 1136 8) && w42.S0.reg .rdx == some (.load 1 0 8) && keeps w42.S0 [.rsi] &&
    w42.S0.reg .rsp == some (.ptr 0 16) && loadSym w42.S0.mem 0 1176 8 == .reg .rsi &&
    writesWithin w42.S0 [(0, 1176, 1184)] && w42.S0.regions == [3392, 8]) = true := by
  decide +kernel

sym_walk w123 := run code jumps cuts 123 (J 8 (.reg .rcx))

theorem w123_ok : (w123.S1.reg .rcx == some (.load 0 832 8) &&
    w123.S1.reg .rdx == some (.bin .add .W64 (.load 1 0 8) (.reg .rdx)) && keeps w123.S1 [.rax, .rsi] &&
    w123.S1.reg .rsp == some (.ptr 0 16) && w123.S1.mem == []) = true := by
  decide +kernel

sym_walk w128 := run code jumps cuts 128 (J 8 (.reg .rcx))

theorem w128_ok : (w128.S0.reg .rcx == some (.load 1 0 8) && keeps w128.S0 [.rax, .rsi] &&
    w128.S0.reg .rsp == some (.ptr 0 16) && w128.S0.mem == []) = true := by
  decide +kernel

sym_walk w129 := run code jumps cuts 129 (J 24 (.reg .rcx))

theorem w129_ok : (w129.S1.reg .rcx == some (.load 1 8 8) && keeps w129.S1 [.rax, .rsi] &&
    w129.S1.reg .rsp == some (.ptr 0 16) && w129.S1.mem == []) = true := by
  decide +kernel

sym_walk w132 := run code jumps cuts 132 (J 8 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))))

theorem w132_ok : (w132.S0.reg .rax == some (.load 1 0 8) && w132.S0.reg .rcx == some (.load 0 1088 8) &&
    keeps w132.S0 [.rsi] && w132.S0.reg .rsp == some (.ptr 0 16) && w132.S0.mem == []) = true := by
  decide +kernel

sym_walk w134 := run code jumps cuts 134 (J 24 (.reg .rcx))

theorem w134_ok : (w134.S1.reg .rax == some (.bin .mul .W64 (.reg .rax) (.lit 2468)) &&
    w134.S1.reg .rcx == some (.load 1 8 8) && keeps w134.S1 [.rsi] && w134.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w134.S1.mem 0 32 8 == .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rax) (.lit 2468)) &&
    writesWithin w134.S1 [(0, 32, 40)] && w134.S1.regions == [3392, 24]) = true := by
  decide +kernel

sym_walk w140 := run code jumps cuts 140 (J 2468 (.bin .add .W64 (.reg .rcx) (.reg .rax)))

theorem w140_ok : (w140.S0.reg .rbp == some (.load 1 2464 4) && w140.S0.reg .r12 == some (.lit 0) &&
    w140.S0.reg .r13 == some (.lit 0) && w140.S0.reg .r14 == some (.lit 8) && w140.S0.reg .r15 == some (.lit 0) &&
    w140.S0.reg .rsp == some (.ptr 0 16) && loadSym w140.S0.mem 0 40 8 == .load 1 2464 4 &&
    loadSym w140.S0.mem 0 840 8 == .lit 0 && loadSym w140.S0.mem 0 848 8 == .lit 8 &&
    loadSym w140.S0.mem 0 856 8 == .lit 0 && loadSym w140.S0.mem 0 864 8 == .lit 0 &&
    loadSym w140.S0.mem 0 872 8 == .lit 8 && loadSym w140.S0.mem 0 880 8 == .lit 0 &&
    writesWithin w140.S0 [(0, 40, 48), (0, 840, 888)] && w140.S0.regions == [3392, 2468]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW42
