module

public import X86.Pilot.NC35TurnRingTW
public meta import X86.Pilot.NC35TurnRingTW

/-! # `Terms::project`'s pool task (`New_call_35`): the rings' turn's walk of the transpose (490 to `memset`), its
columns decided -/

namespace X86.Pilot.NC35TurnRingTWT

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35TurnRingTW

@[expose] public section

sym_walk w490 := run code jumps rcuts 490 S490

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
