/-
  Guest.Functions.Tables.VerifyTablesComplete.FEvals

  `VerifyTables/Evals.lean` on the window `VtF`: an evaluation's read, packing and copy, and the sponge
  after the evaluations.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.FBase
public import Guest.Functions.Tables.VerifyTables.Evals
import Guest.ValRef
import Guest.Data.ValNames.«verify_tables»

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

/-- The evaluations' and permutations' statements lie in the window. -/
theorem vtEval_inF : ∀ k < 153, vtFLo ≤ (vtEvalData.getD k (0, 0)).1 ∧
    (vtEvalData.getD k (0, 0)).1 + (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length ≤ vtFHi := by
  decide +kernel

theorem vtPerm_inF : ∀ j < 38, vtFLo ≤ (vtPermData.getD j (0, 0)).1 ∧
    (vtPermData.getD j (0, 0)).1 + 1 ≤ vtFHi := by
  decide +kernel

/-- **Evaluation `k`**, on the window. -/
theorem vt_evalF {rd : Reader} {σ : Val} (h : VtF rd σ) {k : ℕ} (hk : k < 153) :
    LoadHolds rd (σ (.n (val% «verify_tables» "cursor@5"))) k (σ (.n (vtEvB k))) ∧
      FsPackOk σ (.n (vtEvB k)) (vtEvB k + 1) dsObserve ∧
      σ (.n (vtEvB k + 3)) = σ (.n (vtEvB k)) := by
  rw [vtEvB_eq]
  obtain ⟨_, hs⟩ := h.sliceAt _ _ (vtEval_check k hk) (vtEval_inF k hk)
  unfold vtEvalT at hs
  rw [tb_holdsList_append_noRet (by simp [fsNextT, fsPackT]; rfl), holds_fsNextT] at hs
  obtain ⟨⟨⟨hl, hp⟩, -⟩, hr⟩ := hs
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hr
  exact ⟨hl, hp, hr⟩

/-- **Permutation `j`'s state**, on the window. After `4(j + 1)` evaluations the sponge carries `vtCapV j` with
the last four waiting, and permutation `j`'s capacity outputs are its permutation's. -/
theorem vt_evals_fsF {rd : Reader} {σ : Val} (h : VtF rd σ) :
    ∀ j < 38, (⟨vtCapV σ 0, []⟩ : Fs).absorbAll ((vtEvs σ).take (4 * (j + 1))) dsObserve =
      ⟨vtCapV σ j, (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩ ∧
      vtCapV σ (j + 1) = capOf (Fs.perm ⟨vtCapV σ j,
        (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩) := by
  -- permutation `j`'s facts
  have hperm : ∀ j < 38, vtCapV σ (j + 1) = capOf (Fs.perm ⟨vtCapV σ j,
      (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩) := by
    intro j hj
    have hk := h.atomAt _ _ (vtPerm_check j hj) (vtPerm_inF j hj)
    obtain ⟨-, hC⟩ := ly_keccak hk
    have cell : ∀ i < 4, σ (.n (vtEvB (4 * j + i) + 1)) =
        (Keccak.scalarCells (σ (.n (vtEvB (4 * j + i)))) dsObserve).1 ∧
        σ (.n (vtEvB (4 * j + i) + 2)) =
        (Keccak.scalarCells (σ (.n (vtEvB (4 * j + i)))) dsObserve).2 := by
      intro i hi
      have e := fsPackT_cells (vt_evalF h (k := 4 * j + i) (by omega)).2.1
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    have c0 := cell 0 (by norm_num)
    simp only [Nat.add_zero] at c0
    have hin : ((((List.range 4).flatMap fun i ↦ [V.n (vtEvB (4 * j + i) + 1),
        .n (vtEvB (4 * j + i) + 2)]) ++ vtPermCap j).map σ) =
        rateOf ((((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)) ++ vtCapV σ j := by
      rw [vt_four_eq σ hj, rateOf_eq_cells _ (by simp)]
      simp only [vtCapV, List.range_succ, List.range_zero, List.nil_append,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        pendCells, List.length_cons, List.length_nil, List.cons_append, List.append_nil,
        Nat.add_zero, c0.1, c0.2, (cell 1 (by norm_num)).1, (cell 1 (by norm_num)).2, (cell 2 (by norm_num)).1,
        (cell 2 (by norm_num)).2, (cell 3 (by norm_num)).1, (cell 3 (by norm_num)).2]
      rfl
    rw [hin] at hC
    rw [show vtCapV σ (j + 1) = (lyCap (vtPermData.getD j (0, 0)).2).map σ by
      simp [vtCapV, vtPermCap], hC]
    rfl
  intro j hj
  refine ⟨?_, hperm j hj⟩
  induction j with
  | zero =>
    rw [absorbAll_short _ _ _ (by simp [vtEvs])]
    simp [vtEvs]
  | succ j ih =>
    have ih' := ih (by omega)
    rw [show 4 * (j + 1 + 1) = 4 * (j + 1) + 4 by ring, List.take_add,
      fs_absorbAll_append, ih', tb_absorbAll_full' _ (by simp [vtEvs]; omega) _
        (by simp [vtEvs]; omega) (by simp), ← hperm j (by omega)]

end
end LeanVM.Guest.Functions.Tables
