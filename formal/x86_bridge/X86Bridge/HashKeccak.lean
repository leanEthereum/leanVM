module

public import X86.Model.Keccak
public import Statement.Keccak

/-!
# Keccak-f[1600]: the x86 model is `formal/`'s

`X86.Model.Keccak` copies `formal/Statement/Keccak.lean`'s permutation so that `formal/x86` needs no Mathlib. The copy
is the statement's definition: the constants are the same lists, the lanes, rotations and rounds the same functions
(`round_eq`), hence the same permutation (`keccakF1600_eq`). The proof unfolds one round, never the `24` rounds on a
state.
-/

@[expose] public section

namespace X86Bridge.Hash

/-- `KECCAK_RC`. -/
theorem keccakRC_eq : X86.Model.Keccak.keccakRC = LeanVM.Parameters.keccakRC := rfl

/-- `KECCAK_RHO`. -/
theorem keccakRho_eq : X86.Model.Keccak.keccakRho = LeanVM.Parameters.keccakRho := rfl

/-- `KECCAK_PI`. -/
theorem keccakPi_eq : X86.Model.Keccak.keccakPi = LeanVM.Parameters.keccakPi := rfl

/-- A lane of a state. -/
theorem lane_eq : X86.Model.Keccak.lane = LeanVM.Semantics.Keccak.lane := rfl

/-- A lane's rotation. -/
theorem rot_eq : X86.Model.Keccak.rot = LeanVM.Semantics.Keccak.rot := rfl

/-- **One round is the statement's round.** -/
theorem round_eq : X86.Model.Keccak.round = LeanVM.Semantics.Keccak.round := by
  funext a rc
  simp only [X86.Model.Keccak.round, LeanVM.Semantics.Keccak.round, lane_eq, rot_eq, keccakPi_eq, keccakRho_eq]

/-- **The x86 model's Keccak-f[1600] is the statement's.** -/
theorem keccakF1600_eq : X86.Model.Keccak.keccakF1600 = LeanVM.Semantics.keccakF1600 := by
  funext a
  rw [X86.Model.Keccak.keccakF1600, LeanVM.Semantics.keccakF1600, keccakRC_eq, round_eq]

end X86Bridge.Hash

end
