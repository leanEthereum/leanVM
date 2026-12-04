/-
  Guest.Functions.Tables.VtWordsC

  `verify_tables` complete within its words interface's bound (`vtMax`), by a tree within its weight bound
  (`vtWeightB`).
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.AWeight
public import Guest.Functions.Tables.VtWords
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `verify_tables`' own buffers: their shared tables at most `12(μ + 1)` words a table. -/
theorem VtHonest.sizes_sum_le (H : VtHonest) (hμ : H.μ < 32) : H.sizes.sum ≤ 4190 + H.μ := by
  simp only [VtHonest.sizes, VtHonest.shSizes, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
  omega

theorem vt_bound_le {H : VtHonest} (W : VtWords fs) (hμ : H.μ < 32) (hn : H.n < 31) :
    fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBs W.Kf W.Ksh (vtRunB fs W.K10 H.n)).sum + ifFrames fs vtPre) ≤
      vtMax fs W := by
  refine le_trans ?_ (vtBnd_le_vtMax W hμ hn)
  have := H.sizes_sum_le hμ
  unfold vtBnd
  omega

/-- **`verify_tables` within its words, by its honest node**: its valuation the honest one at its own buffers, which the
memory holds (`vtQn`). -/
theorem verify_tables_completeAtWWR {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H)
    (hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases) (W : VtWords fs) {ω : Opcode → FnId → ℕ}
    (Ww : VtWeights ω) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧
        ∃ σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ vtQn H B rd σ) (vtMax fs W) :=
  (verify_tables_completeAtTBWR' hκ h hs B W.Kf W.Ksh W.K10 W.hKf W.hsh W.h10 ω Ww.Kvw Ww.Wss Ww.Kw10 Ww.hKvw
    Ww.hssw Ww.h10w).monoV (vt_bound_le W hμ hn) fun _ _ _ _ h ↦ h

end
end LeanVM.Guest.Functions.Tables
