/-
  LeanVM.Guest.B1.Tables.VtC.ABS

  `verify_tables`' statements `0 ..< g_zc_n` on a memory holding its words, at the oracle's
  valuation: the prefix and the bus sides.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ABDefs
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# Up to the table sumcheck

On a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation: `vtAB_hyp`, the bus
sides' hypotheses (`VtBHyp`), the prefix's from `vtP_hypA`; `vtAB_bus`: statements `0 ..< g_zc_n`
hold (`vtP_secS`, `vtB_complete`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut ptr_add)

@[expose] public section

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWb H cert fs fp) (H.args B)

theorem VtMem.cur (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr B.cur) (H.xs5 ++ [H.bv] ++ H.xsR ++ H.sentW) :=
  M.linR (q := (B.cur, H.curW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem VtMem.fs0 (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.fsE) (cellsList S₀) :=
  M.linR (q := (B.fsE, cellsList S₀)) (by simp [VtHonest.linLAt])

theorem vtAB_param {i : ℕ} (hi : i < 16) : σh (.n i) = (H.args B).getD i 0 := vt_param rfl hi

set_option maxRecDepth 10000 in
/-- **The bus sides' hypotheses** on a memory holding `verify_tables`' words. -/
theorem vtAB_hyp (h : H.Ok) (hs : VtShape H) (M : VtMem H B cert fs S₀ fp fps rd) :
    VtBHyp rd (vtWb H cert fs fp) (H.args B)
      ⟨H.point, H.lm, H.rows, H.weights, H.xs5, H.bv, H.values, H.bc, H.pi⟩ := by
  have A := vtP_hypA H B cert fs S₀ fp le_rfl h hs M.low M.linP fun _ _ ↦ rfl
  obtain ⟨-, -, -, -, -, -, -, sPad, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP fun _ _ ↦ rfl
  have lin : ∀ q ∈ (H.linL B).tail, ReadsAt rd (ptr q.1) q.2 := fun q hq ↦ M.linR (List.mem_cons_of_mem _ hq)
  exact
    { A with
      hwl := hs.hwl
      hW := lin (B.fpw, H.weights) (by simp [VtHonest.linL])
      hll := hs.hll
      hleaves := lin (B.leaves, H.values) (by simp [VtHonest.linL])
      hcap := fun i hi ↦ ⟨_, M.fs0 (8 + i) (by simp [cellsList]; omega), by
        interval_cases i
        exacts [cellsOfState_limb2 S₀ false 8, cellsOfState_limb2 S₀ false 9, cellsOfState_limb2 S₀ false 10,
          cellsOfState_limb2 S₀ false 11, cellsOfState_limb2 S₀ false 12]⟩
      hpw := sPad
      hbc := hs.hbc }

/-- **Statements `0 ..< g_zc_n`.** -/
theorem vtAB_bus (h : H.Ok) (hs : VtShape H) (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ s ∈ vtPre.take (pos% «verify_tables» "g_zc_n"), VSH (coreProgram.Rel rd) rd σh s := by
  obtain ⟨sV, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP fun _ _ ↦ rfl
  have hB := (vtB_complete (vtAB_hyp h hs M)).1
  have hall := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "block_index_mle")
    (l2 := span% «verify_tables» "block_index_mle" "g_zc_n") sV (by simpa using hB)
  simpa using hall

end

end
end LeanVM.Guest.B1.Tables
