/-
  LeanVM.Guest.Budget.DeployedBudget

  The deployed budget (`deployedBudget Bvf`): `mainBudget` at the deployed frame sizes, the static
  certificates' words (`Count.wSB`, `Count.wSK`) and counts (`Count.mainCounts`, `Budget/MvCount`'s claim lists and
  `da_verify`, `Budget/LeanPcsCount`'s raw leanPCS statement), the children's loops' static counts
  (`kidStC`, `ccS`, `kidPfV`, `Budget/KidLoopsCount`), the jump table's `SET`s and `main_loop3`'s
  arms (`Deployed.xmssArmC`).
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.Final
public import LeanVM.Guest.Deployed.CntWeight
public import LeanVM.Guest.Budget.MvCount
public import LeanVM.Guest.Deployed.ArmBound
public import LeanVM.Guest.Budget.KidLoopsCount
public import LeanVM.Guest.Budget.LeanPcsCount
public import LeanVM.Guest.Budget.MergeTables
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- **The weights of `main`'s callees at `op`'s instructions**: the static ones' certificates,
the claim lists and `da_verify` by their trees' shapes (`Budget.clW_le`, `Budget.dvW_le`),
a raw leanPCS statement by its shape (`statement_weight_le`), a merge by its shape (`merge_weight_le`). -/
noncomputable def mainCounts (op : Opcode) :
    Budget.MainCounts (Deployed.ωArm Deployed.xmssArmC op) Deployed.fs where
  kExp := kcExp op
  exp := kcExp_weightLe op
  kSd := kcSd op
  sd := kcSd_weightLe op
  kDupX := kcDupX op
  dupX := kcDupX_loop op
  kDupS := kcDupS op
  dupS := kcDupS_loop op
  kDupP := kcDupP op
  dupP := kcDupP_loop op
  kRawX := kcRawX op
  rawX := kcRawX_loop op
  kRawS := kcRawS op
  rawS := kcRawS_loop op
  kLeanPcsPin := kcLeanPcsPin op
  leanPcsPin := kcLeanPcsPin_loop op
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
  leanPcsA := leanPcsStmtC op
  leanPcsS := leanPcsClaimC op
  leanPcs := fun _ _ _ _ _ _ hv hb hs h1 hraw hns => statement_weight_le op h1 hraw hns hs hv hb
  mergeA := mergeC op
  merge := fun _ _ _ _ _ _ _ hv hb hs h1 h2 h12 => merge_weight_le op h1 h2 h12 hs hv hb

end
end LeanVM.Guest.Count

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node
open LeanVM.Guest.End (Budget)

@[expose] public section

/-- **The deployed budget**, `verify_sub`'s words `Bvf μ r` and `main_loop8`'s iteration's
instructions `kidPfV op μ r` for a child of announced stack log `μ` and rate `r`,
`verify_lean_pcs_statement`'s words `Count.leanPcsStmtW` a raw statement and `Count.leanPcsClaimW`
an opening proof, `merge_lean_pcs_statements`' words `Count.mergeW` a merge. -/
noncomputable def deployedBudget (Bvf : ℕ → ℕ → ℕ) : Budget :=
  mainBudget Deployed.fs Count.wSB Count.wSK Bvf Count.leanPcsStmtW Count.leanPcsClaimW Count.mergeW
    (Deployed.ωArm Deployed.xmssArmC)
    Count.mainCounts kidStC ccS kidPfV Deployed.jtSets

end
end LeanVM.Guest.Budget
