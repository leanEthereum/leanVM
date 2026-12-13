/-
  Guest.CompletenessBounds.DeployedBudget

  The deployed budget (`deployedBudget Bvf`): `mainBudget` at the deployed frame sizes, the static
  certificates' words (`Count.wSB`, `Count.wSK`) and counts (`Count.mainCounts`, `CompletenessBounds/MvCount`'s claim lists and
  `da_verify`), the children's
  `main_loop2`'s arms (`BytecodeLevel.xmssArmC`).
-/

module

public import Guest.CoreRef
public import Guest.CompletenessBounds.Final
public import Guest.BytecodeLevel.CntWeight
public import Guest.CompletenessBounds.MvCount
public import Guest.BytecodeLevel.ArmBound
public import Guest.CompletenessBounds.L5Count
import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- **The weights of `main`'s callees at `op`'s instructions**: the static ones' certificates,
the claim lists and `da_verify` by their trees' shapes (`Budget.clW_le`, `Budget.dvW_le`). -/
noncomputable def mainCounts (op : Opcode) :
    Budget.MainCounts (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) BytecodeLevel.fs where
  kExp := kcExp op
  exp := kcExp_weightLe op
  kSd := kcSd op
  sd := kcSd_weightLe op
  kL1 := kcL1 op
  l1 := kcL1_loop op
  kL2 := kcL2 op
  l2 := kcL2_loop op
  kL3 := kcL3 op
  l3 := kcL3_loop op
  kL4 := kcL4 op
  l4 := kcL4_loop op
  aggC := kcAggC op
  aggD := kcAggD op
  agg := kcAgg_le op
  clA := kcClA op
  clS := kcClS op
  cl := fun _ _ _ _ n _ hv hb hT hn =>
    (Budget.cl_weight_le op hn hT hv hb).trans (Budget.clW_le op n)
  dvA := kcDvA op
  dvR := kcDvR op
  dvP := kcDvP op
  dv := fun _ _ _ _ r L _ hv hb hT h1 hr hL => by
    have hm : r ≤ guest_const% DA_MAX_ROWS := hr
    have hlo : r ≤ 2 ^ L := by rw [hL]; exact hr
    have hL5 : L = guest_const% DA_LOG_MAX_ROWS := Nat.pow_right_injective le_rfl (hL.trans rfl)
    exact (Budget.dv_weight_le op (by omega) (le_trans hm (by norm_num)) hlo hL5 hT hv hb).trans
      (Budget.dvW_le op hlo hL5)

end
end LeanVM.Guest.Count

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
