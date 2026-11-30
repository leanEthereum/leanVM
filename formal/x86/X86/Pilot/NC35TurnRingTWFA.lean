module

public import X86.Pilot.NC35TurnRingTWF
import all X86.Pilot.NC35TurnRingTWF

/-! # `Terms::project`'s pool task (`New_call_35`): the fold's 64 turns, decided -/

namespace X86.Pilot.NC35TurnRingTWFA

open X86.Sym X86.Pilot.NC35TurnRingTWF

@[expose] public section

theorem fOk_all : ∀ i < 64, fOk i = true := by decide +kernel

/-- Turn `i`'s one leaf. -/
theorem fT_some {i : Nat} (hi : i < 64) : ∃ lf, fT i = some [lf] ∧ fLeaf i lf = true := by
  have h := fOk_all i hi
  unfold fOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC35TurnRingTWFA
