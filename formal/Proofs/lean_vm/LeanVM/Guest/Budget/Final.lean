/-
  LeanVM.Guest.Budget.Final

  The budget `mainBudget` and the bounds on `main`'s callees' instructions it rests on.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.MainCount
public import LeanVM.Guest.Budget.Instrs
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainWords
public import LeanVM.Guest.B1.Main.MainGoalsDvT
import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Facts.SubMultiset
import LeanVM.Facts.NodeRelation
import LeanVM.Guest.B1.LeanPcs.Placed

/-!
# `main`'s budget

`mainBudget`: `main`'s words (`mainWords`) at the static bounds and `verify_sub`'s words at each child's announced
stack log and rate, and its instructions (`mainInstrs`) at the callees' weights, the children's
loops' `kidStLin` and `kidPfLin` and the jump table's. `claims_lt`, `clHonest_weight`,
`lpHonest_weight`, `dvNH_weight`: the claim lists', the raw leanPCS statement's loop's and
`da_verify`'s instructions on their honest trees within `MainCounts`' affine bounds.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol
open LeanVM.Guest.End (Budget work bytecode)
open LeanVM.Guest.B1.Main (hm hDvNH)

@[expose] public section

/-- **The budget**: `main`'s words (`mainWords`) at the static bounds `SB`, `SK`,
`verify_sub`'s words `Bvf μ r` at a child's announced stack log `μ` and rate `r` and
`verify_lean_pcs_statement`'s words `leanPcsW` a raw statement and `leanPcsWS` an opening proof,
`merge_lean_pcs_statements`' words `mergeW` a merge, and its instructions (`mainInstrs`) at the callees' weights `H`, the children's loop's
instructions `kidStLin (c5 op) (s5 op)`, the children's proofs' loop's `kidPfLin (v5 op)` and the
jump table's `jt`. -/
def mainBudget (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bvf : ℕ → ℕ → ℕ) (leanPcsW leanPcsWS mergeW : ℕ)
    (ω : Opcode → FnId → ℕ)
    (H : ∀ op, MainCounts (ω op) fs) (c5 s5 : Opcode → ℕ) (v5 : Opcode → ℕ → ℕ → ℕ)
    (jt : Opcode → ℕ) : Budget :=
  ⟨B1.Main.mainWords fs SB SK Bvf leanPcsW leanPcsWS mergeW, fun op => mainInstrs (H op) (c5 op) (s5 op) (v5 op) (jt op)⟩

/-- The declared claims of each list are at most the coverage slots (`declared_le_coverageSlots`),
below `2^23`. -/
theorem claims_lt {s : NodeStatement} {w : NodeWitness} (hl : GuestLimits s w) :
    s.claims.xmss.length < 2 ^ 23 ∧ s.claims.sphincs.length < 2 ^ 23 ∧
      s.claims.leanPcs.length < 2 ^ 23 := by
  have hd := declared_le_coverageSlots hl.signatureClaimsHeld hl.leanPcsStatementsHeld
  have hc := hl.coverageSlotsBelow2Pow23
  omega

/-- **`main`'s claim lists' instructions** on their honest trees: `clA + clS · n` on `n` entries. -/
theorem clHonest_weight {ω fs : FnId → ℕ} (H : MainCounts ω fs) {n : ℕ} (hn : n < 2 ^ 23) (rd : Reader) (t : Tree)
    (args rets : List E) (hnm : t.name = fn_idx% «claim_list_digest») (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : B1.Main.clHonest n t) : t.weight ω ≤ H.clA + H.clS * n :=
  H.cl rd t args rets n hnm hv hb hT (by omega)

/-- A tree of a statement's shape is `verify_lean_pcs_statement`'s. -/
theorem statementShp_name {ns : List ℕ} {t : Tree} (h : (statementShp ns).Holds coreProgram t) :
    t.name = fn_idx% «verify_lean_pcs_statement» := by
  rw [statementShp, statementShpAt, Shp.Holds] at h
  obtain ⟨σ, bufs, ks, rfl, -⟩ := h
  rfl

/-- **`main`'s raw leanPCS statement's loop's instructions** on its honest tree, statement `j`'s
`verify_lean_pcs_statement` tree of the shape of a statement at its claims' sizes: the loop's frame
and `leanPcsA` per statement, `leanPcsS` per opening proof. -/
theorem lpHonest_weight {ω fs : FnId → ℕ} (H : MainCounts ω fs) {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} {Pd : Tree → Prop} {Pws Pvs Pms : ℕ → Tree → Prop} (hr : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w)
    (hPw : ∀ j (hj : j < w.rawLeanPcs.length) (t : Tree), Pws j t →
      (statementShp (claimSizes (w.rawLeanPcs[j].2.map (·.claim)))).Holds coreProgram t)
    (rd : Reader) (t : Tree) (args rets : List E) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : (B1.Main.mainPredsH iv s w Pd Pws Pvs Pms).Tr t) :
    t.weight ω ≤ (ω fn_idx% main_loop5 + H.leanPcsA) * (work s w).rawLeanPcs + H.leanPcsS * (work s w).rawLeanPcsOpeningProofs := by
  have hV : ∀ j, j < w.rawLeanPcs.length → ∀ (rd : Reader) (t : Tree) (args rets : List E), Pws j t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight ω ≤ H.leanPcsA + H.leanPcsS * (w.rawLeanPcs.map fun p => p.2.length).getD j 0 := by
    intro j hj rd t args rets hP hv hb
    have hs := hPw j hj t hP
    have hsn : w.rawLeanPcs[j].2 = w.leanPcsClaims := B1.Main.rawLeanPcs_snd (List.getElem_mem hj)
    have hw := H.leanPcs rd t args rets _ (statementShp_name hs) hv hb hs
      (by rw [claimSizes, List.length_map, List.length_map]
          exact (NodeWitness.rawLeanPcs_length (List.getElem_mem hj)).1)
      (by rw [claimSizes, List.length_map, List.length_map, hsn]
          exact B1.Main.leanPcsClaims_le hl)
      (B1.LeanPcs.leanPcsSizes_bounds (hr.leanPcsStatementsHeld.raw_verify (List.getElem_mem hj)))
    rw [claimSizes, List.length_map, List.length_map] at hw
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]
    exact hw
  have hT' : B1.Main.LpFrom (fun j => (B1.Main.slotsOf (B1.Main.pPlan s w)).getD j 0) Pws
      w.rawLeanPcs.length 0 t := hT
  have h := slot_weight_le_lin ω B1.Main.lp_is H.leanPcsA H.leanPcsS (fun j => (w.rawLeanPcs.map fun p => p.2.length).getD j 0)
    w.rawLeanPcs.length hV hT' hv hb
  have e : iterSum (fun j => (w.rawLeanPcs.map fun p => p.2.length).getD j 0) 0 w.rawLeanPcs.length =
      (work s w).rawLeanPcsOpeningProofs := by
    rw [iterSum_eq_sum_range]
    simp only [Nat.zero_add]
    have h1 := B1.Main.sum_range_getD (w.rawLeanPcs.map fun p => p.2.length)
    rwa [List.length_map] at h1
  rw [e] at h
  exact h

/-- **`main`'s `da_verify`'s instructions** on its honest tree at the checked blob matrix: `dvA`,
`dvR` per row and `dvP` per padded row. -/
theorem dvNH_weight {ω fs : FnId → ℕ} (H : MainCounts ω fs) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hr : NodeRelation bytecode iv s w) (hnd : (hm fs 0 iv s w).nd = 1) (rd : Reader) (t : Tree)
    (args rets : List E) (hnm : t.name = fn_idx% «da_verify») (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : hDvNH w t) :
    t.weight ω ≤ H.dvA + H.dvR * (work s w).rawDaRows + H.dvP * (work s w).rawDaPad := by
  obtain ⟨p, hp, -, hw⟩ := B1.Main.checked_da fs 0 hr hnd
  have er : (work s w).rawDaRows = p.2.rows.length := by
    simp [work, hp]
  have ep : (work s w).rawDaPad = 2 ^ B1.Da.wLog p.2 := by
    simp [work, hp, LeanDa.maxRows, B1.Da.wLog]
  unfold hDvNH at hT
  rw [hp] at hT
  simp only [Option.map_some, Option.getD_some] at hT
  rw [er, ep]
  exact H.dv rd t args rets _ _ hnm hv hb hT hw.1 hw.2.1 rfl

end
end LeanVM.Guest.Budget
