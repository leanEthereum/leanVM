module

public import X86.Pilot.NC35TurnRingTW
public meta import X86.Pilot.NC35TurnRingTW

/-! # `Terms::project`'s pool task (`New_call_35`): the rings' turn's walk of the transpose (490 to `memset`), its
columns decided -/

namespace X86.Pilot.NC35TurnRingTWT

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnRingTW

@[expose] public section

sym_walk w490 := run code jumps rcuts 490 S490

/-- The walk's writes, the call to `memset(G + 1696, 0, 1024)`, the registers the turn keeps. -/
theorem w490_ok : (w490.S0.reg .rdi == some (.ptr 0 1728) && w490.S0.reg .rdx == some (.lit 1024) &&
    w490.S0.reg .rsp == some (.ptr 0 24) && w490.S0.reg .r15 == some (.ptr 0 576) &&
    kps w490.S0 [.rbx, .rbp, .r12, .r13, .r14] &&
    writesWithin w490.S0 [(0, 24, 32), (0, 224, 256), (0, 576, 608), (0, 1728, 1792), (0, 3776, 3840),
      (0, 4800, 5312)] && w490.S0.regions == [5920]) = true := by
  decide +kernel

/-! ## The columns, decided (a walk state does not unfold in another module) -/

theorem col01 : colOk w490.S0 0 = true ∧ colOk w490.S0 1 = true := by decide +kernel
theorem col23 : colOk w490.S0 2 = true ∧ colOk w490.S0 3 = true := by decide +kernel
theorem col45 : colOk w490.S0 4 = true ∧ colOk w490.S0 5 = true := by decide +kernel
theorem col67 : colOk w490.S0 6 = true ∧ colOk w490.S0 7 = true := by decide +kernel

/-- **Every column.** -/
theorem col_all : ∀ j < 8, colOk w490.S0 j = true := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact col01.1
  · exact col01.2
  · exact col23.1
  · exact col23.2
  · exact col45.1
  · exact col45.2
  · exact col67.1
  · exact col67.2


end

end X86.Pilot.NC35TurnRingTWT
