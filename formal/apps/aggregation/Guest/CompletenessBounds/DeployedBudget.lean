/-
  Guest.CompletenessBounds.DeployedBudget

  The deployed budget (`deployedBudget Bvf`): `mainBudget` at the deployed frame sizes, the static
  certificates' words (`Count.wSB`, `Count.wSK`) and counts (`Count.mainCounts`, `CompletenessBounds/MvCount`), the children's
  loop's static counts (`l5C`, `ccS`, `vsCnt`, `CompletenessBounds/L5Count`), the jump table's `SET`s and
  `main_loop2`'s arms (`BytecodeLevel.xmssArmC`).
-/

module

public import Guest.CoreRef
public import Guest.CompletenessBounds.Final
public import Guest.BytecodeLevel.CompleteDeployed
public import Guest.BytecodeLevel.RunsFit
public import Guest.BytecodeLevel.CntWeight
public import Guest.Functions.Sig.XmssSegComplete
public import Guest.Functions.Sig.SphincsCompleteHolds
public import Guest.Count.Instances
public import Guest.CompletenessBounds.MvCount
public import Guest.BytecodeLevel.ArmBound
public import Guest.CompletenessBounds.L5Count
public import Guest.AcceptableChild

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node
open LeanVM.Guest.End (Budget)

@[expose] public section

/-- **The deployed budget**, `verify_sub`'s words `Bvf μ r` and instructions `vsCnt op μ r` for a
child of announced stack log `μ` and rate `r`. -/
noncomputable def deployedBudget (Bvf : ℕ → ℕ → ℕ) : Budget :=
  mainBudget BytecodeLevel.fs Count.wSB Count.wSK Bvf (BytecodeLevel.ωArm BytecodeLevel.xmssArmC) Count.mainCounts l5C ccS vsCnt
    BytecodeLevel.jtSets

end
end LeanVM.Guest.Budget
