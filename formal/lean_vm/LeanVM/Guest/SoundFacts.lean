/-
  LeanVM.Guest.SoundFacts

  The certificate facts B2's soundness reads off the kernel's checks of the deployed bytecode,
  semantics-free: the checked windows and the powers of `g`.
-/

module

public import LeanVM.Guest.SoundBase
public import LeanVM.Guest.Checked

/-!
# The checks' facts

What `Sound.lean` reads off the kernel's checks (`Checked.all_ok`), none of it about the semantics
of `KECCAK`: every window of every function passes (`winOk_of`), and the jump table the checks
read is the one `__jump_tables` writes (`jtHolds_of`). The facts that do not need the checks are
in `SoundBase`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

theorem certOf_pows_ok (j : ℕ) : (certOf j).facts.pows.Ok := by
  rw [certOf_pows]
  exact PowTree.ok_of_okW Checked.powTree_ok

theorem winOk_of {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    ∀ i ≤ (certOf j).cuts.length, checkWin glob (fnOf j) (coreOf j) (certOf j) (j == 1) i = true :=
  Checked.all_ok j h1 h2

theorem jtHolds_of {κ : ℕ} {L : MemoryImage κ} (h : JumpTables L) : JTHolds glob L :=
  JumpTable.jt_of_jumpTables h (PowTree.ok_of_okW Checked.powTree_ok)

end
end LeanVM.Guest.End
