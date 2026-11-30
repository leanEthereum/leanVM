module

public import X86.Pilot.NewCall0XW42
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW42

/-!
# `New_call`'s head on the leanSPHINCS arm (492 to `push_packed`)

As `NewCall0XW42`, a cut after each load through a pointer, so a walk knows the frame and one object the closure
points to (region 1): `w492` (the raw orders' pair `*cw 64`: the leanSPHINCS order's header), `w495` (that header: its
length's check, to the panic at 2736, or its pointer), `w499` (the slot's entry), `w501` (the signatures' header: its
length's check, the tuple, the empty hints' header at 96, the message's address at 24, `push_packed("sp_rand")`).
-/

namespace X86.Pilot.NewCall0SW42

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0XW42

@[expose] public section

/-- The cuts. -/
def cutsS : List Nat := 495 :: 499 :: 501 :: NewCall0XW42.cuts

sym_walk w492 := run code jumps cutsS 492 (J 16 (.load 0 832 8))

theorem w492_ok : (w492.S0.reg .rax == some (.load 1 8 8) && keeps w492.S0 [.rcx] &&
    w492.S0.reg .rsp == some (.ptr 0 16) && w492.S0.mem == []) = true := by
  decide +kernel

sym_walk w495 := run code jumps cutsS 495 (J 24 (.reg .rax))

theorem w495_ok : (w495.S1.reg .rax == some (.load 1 8 8) && w495.S1.reg .r13 == some (.ptr 0 912) &&
    keeps w495.S1 [.rcx] && w495.S1.reg .rsp == some (.ptr 0 16) && w495.S1.mem == []) = true := by
  decide +kernel

sym_walk w499 := run code jumps cutsS 499 (J 8 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rcx) (.lit 8))))

theorem w499_ok : (w499.S0.reg .rax == some (.load 1 0 8) && w499.S0.reg .rcx == some (.load 0 1096 8) &&
    keeps w499.S0 [.r13] && w499.S0.reg .rsp == some (.ptr 0 16) && w499.S0.mem == []) = true := by
  decide +kernel

/-- The tuple, as the walk from 501 computes it. -/
def tupS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rax) (.lit 7804))

sym_walk w501 := run code jumps cutsS 501 (J 24 (.reg .rcx))

theorem w501_ok : (w501.S1.reg .rbx == some (.load 1 8 8) && w501.S1.reg .rbp == some tupS &&
    w501.S1.reg .r12 == some (.bin .mul .W64 (.reg .rax) (.lit 7804)) && keeps w501.S1 [.r13] &&
    w501.S1.reg .r14 == some (.lit 0) && w501.S1.reg .r15 == some (.bin .add .W64 (.lit 4704) tupS) &&
    w501.S1.reg .rcx == some (.bin .add .W64 (.lit 4704) tupS) && w501.S1.reg .rdx == some (.lit 7) &&
    w501.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.d09385c813c708e36c6709a273464e33.21")) &&
    w501.S1.reg .rdi == some (.ptr 0 112) && w501.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w501.S1.mem 0 8 8 == .retAddr && loadSym w501.S1.mem 0 40 8 == .bin .add .W64 (.lit 32) tupS &&
    loadSym w501.S1.mem 0 112 8 == .lit 0 && loadSym w501.S1.mem 0 128 8 == .lit 0 &&
    writesWithin w501.S1 [(0, 8, 16), (0, 40, 48), (0, 112, 136)] && w501.S1.regions == [3392, 24]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0SW42
