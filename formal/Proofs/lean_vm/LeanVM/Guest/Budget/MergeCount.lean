/-
  LeanVM.Guest.Budget.MergeCount

  `main`'s merge loop (`main_loop9`): its trees' instructions on an honest run, a constant a merge.
-/

module

public import LeanVM.Guest.Budget.RawLeanPcsCount
public import LeanVM.Guest.Budget.MainCount
public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.B1.Main.MergeGoals
public import LeanVM.Guest.Complete
import LeanVM.Facts.NodeRelation

/-!
# The merge's loop's instructions

On an honest run, the merge's tree has the shape of a merge of its two statements' claim hashes, `1` to `255` of
them together (`hMergeH_lengths`), so each iteration of `main_loop9` weighs at most its frame and `mergeA`
(`mgHonest_weight`, by `slot_weight_le_lin`).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## On an honest run -/

/-- A tree of a merge's shape is `merge_lean_pcs_statements`'. -/
theorem mergeShp_name {S : ℕ → Shp} {a b : ℕ} {t : Tree} (h : (B1.LeanPcs.mergeShp S a b).Holds coreProgram t) :
    t.name = fn_idx% «merge_lean_pcs_statements» := by
  rw [B1.LeanPcs.mergeShp, Shp.Holds] at h
  obtain ⟨σ, bufs, ks, rfl, -⟩ := h
  rfl

/-- **The merge's claim counts on an honest run**: each statement's at least one, at most `255` together. -/
theorem hMergeH_lengths {iv : Digest256} {s : NodeStatement} {w : LeanVM.Node.NodeWitness}
    (hr : LeanVM.Node.NodeRelation End.bytecode iv s w) (h0 : (B1.Main.hMergeP s w).length ≠ 0) :
    1 ≤ (B1.Main.hMergeH s w).1.length ∧ 1 ≤ (B1.Main.hMergeH s w).2.length ∧
      (B1.Main.hMergeH s w).1.length + (B1.Main.hMergeH s w).2.length ≤ _root_.LeanPcs.maxClaimsPerStatement := by
  obtain ⟨h₁, h₂, _, hmg, _, hst'⟩ := w.merge_of_mergedLeanPcs h0
  have hH : B1.Main.hMergeH s w = (h₁, h₂) := by simp [B1.Main.hMergeH, hmg]
  rw [hH]
  obtain ⟨-, hall⟩ := hr.leanPcsStatementsHeld.merge (merge := (h₁, h₂)) (by simp [hmg])
  obtain ⟨_, -, hs₁⟩ := hall h₁ (by simp)
  obtain ⟨_, -, hs₂⟩ := hall h₂ (by simp)
  have l₁ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hs₁
  have l₂ := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hs₂
  have l := LeanVM.LeanPcs.length_of_statementOfHashes_eq_some hst'
  rw [List.length_append] at l
  exact ⟨l₁.1, l₂.1, l.2⟩

/-- **`main`'s merge loop's instructions** on its honest tree, the merge's tree of the shape of a merge
of its statements: the loop's frame and `mergeA` per merge. -/
theorem mgHonest_weight {ω fs : FnId → ℕ} (H : MainCounts ω fs) {iv : Digest256} {s : NodeStatement}
    {w : LeanVM.Node.NodeWitness} {Pd : Tree → Prop} {Pws Pvs Pms : ℕ → Tree → Prop}
    (hr : LeanVM.Node.NodeRelation End.bytecode iv s w)
    (hPm : ∀ j, j < (B1.Main.hMergeP s w).length → ∀ t : Tree, Pms j t →
      (B1.LeanPcs.mergeShp stmtHashShp (B1.Main.hMergeH s w).1.length (B1.Main.hMergeH s w).2.length).Holds
        coreProgram t)
    (rd : Reader) (t : Tree) (args rets : List E) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : (B1.Main.mainPredsH iv s w Pd Pws Pvs Pms).Tm t) :
    t.weight ω ≤ (ω fn_idx% «main_loop9» + H.mergeA) * (End.work s w).merges := by
  refine (slot_weight_le_lin ω B1.Main.mg_is H.mergeA 0 (fun _ => 0) (B1.Main.hMergeP s w).length
    (fun j hj rd' t' args' rets' hP hv' hb' => ?_) hT hv hb).trans (le_of_eq (by rw [Nat.zero_mul, Nat.add_zero]; rfl))
  rw [Nat.zero_mul, Nat.add_zero]
  have hs := hPm j hj t' hP
  obtain ⟨l₁, l₂, l⟩ := hMergeH_lengths hr (by omega)
  exact H.merge rd' t' args' rets' _ _ (mergeShp_name hs) hv' hb' hs l₁ l₂ l

end
end LeanVM.Guest.Budget
