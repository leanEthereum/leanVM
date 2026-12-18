/-
  LeanVM.Guest.SoundFacts

  The certificate facts B2's soundness reads off the kernel's checks of the deployed bytecode,
  semantics-free: the windows' static checks and the powers of `g`.
-/

module

import LeanVM.Guest.SoundBase
import LeanVM.Guest.Emit.All
public import LeanVM.Guest.CheckStaticSound
public import LeanVM.Guest.Glob
public import LeanVM.Guest.JumpTable
public import LeanVM.Guest.Mode.JumpTables
import LeanVM.Guest.Checked.PowTree

/-!
# The checks' facts

What `Sound.lean` reads off the kernel's checks, none of it about the semantics of `KECCAK`: every
window of every function passes its static checks (`staticOk_of`, the verified emitter's where its
checks pass, `Emit.staticOk_all`), and the jump table the checks
read is the one `__jump_tables` writes (`jtHolds_of`). The facts that do not need the checks are
in `SoundBase`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

theorem certOf_pows_ok (j : ℕ) : (certOf j).facts.pows.Ok := by
  rw [certOf_pows]
  exact PowTree.ok_of_okW Checked.powTree_ok

/-- Every window of a function passes its static checks (`Check.StaticOk`). -/
theorem staticOk_of {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : StaticOk (coreOf j) (certOf j) :=
  Emit.staticOk_all j h1 h2

theorem jtHolds_of {κ : ℕ} {L : MemoryImage κ} (h : JumpTables L) : JTHolds glob L :=
  JumpTable.jt_of_jumpTables h (PowTree.ok_of_okW Checked.powTree_ok)

end
end LeanVM.Guest.End
