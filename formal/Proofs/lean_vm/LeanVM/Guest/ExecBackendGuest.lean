/-
  LeanVM.Guest.ExecBackendGuest

  The executor runs the guest program to completion on the statement's advice: `Security/`'s
  `GuestExecutionComplete`, at the guest's world `W0`, through the back end.
-/

module

public import LeanVM.Guest.ExecBackend
public import LeanVM.Guest.Compiled.Cpl.ExecW0
public import LeanVM.Guest.Compiled.Cpl.WholeChecked
public import LeanVM.Guest.Compiled.K.TAll
public import LeanVM.Guest.CoreMode.Gen.All

/-!
# The executor on the guest

* `moded_guest`: every reference run of the guest is moded (`CoreMode.moded_ref`, from the heap
  certificates and the families, kernel-checked per function).
* `backendOk_W0`: the back end compiles the guest's traced program to `guestAssembled`, its
  constant parameters already found (`KEval.guest_compileTraced_ok`, `KEval.withConstTable_guest`),
  the checked back end accepts `W0` (`Cpl.guest_compileChecked`), and the assembled program's main
  frame and hints are the statement's advice (`KEval.guestAssembled_mainFrame_ok`,
  `KEval.guestAssembled_hints_ok`), each kernel-checked function by function (`Guest/Compiled/K/`).
* `guestExecution_complete_holds : GuestExecutionComplete`, by `guestExecution_complete_of` at
  `W0` (`Cpl.runOk_W0 moded_guest`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Node
open LeanVM.Guest.Completeness
open LeanVM.Guest.Compiled.Cpl (W0 keyedG guestAssembled)

@[expose] public section

/-- **Every reference run of the guest is moded.** -/
theorem moded_guest : Compiled.Cpl.ModedGuest := fun _ hr ↦ CoreMode.moded_ref hr

/-- **The guest through the back end at `W0`.** -/
theorem backendOk_W0 : BackendOk W0 guestAssembled :=
  Compiled.Cpl.backendOk_W0_of Compiled.KEval.guest_compileTraced_ok Compiled.KEval.withConstTable_guest
    Compiled.Cpl.guest_compileChecked Compiled.KEval.guestAssembled_mainFrame_ok
    Compiled.KEval.guestAssembled_hints_ok

/-- **The executor runs the guest program to completion on the statement's advice**: `Security/`'s
`GuestExecutionComplete`, the field `guestExecutionComplete` of `Security.Theorems`. -/
theorem guestExecution_complete_holds : GuestExecutionComplete :=
  guestExecution_complete_of backendOk_W0 (Compiled.Cpl.runOk_W0 moded_guest)

end
end LeanVM.Guest.EndExec

/-- info: 'LeanVM.Guest.EndExec.guestExecution_complete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_holds
