/-
  Guest.Functions.Tables.VerifyTablesComplete.ABF

  `verify_tables`' window data on its honest run: the evaluations, the table terms, the table
  sumcheck's last sponge pointer.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABZ
public import Guest.Functions.Tables.VerifyTablesComplete.FComplete
public import Guest.Functions.Tables.VerifyTablesComplete.ZTail
import Guest.Functions.Tables.VerifyTablesComplete.APull
import Guest.Functions.Tables.VerifyTables.AsmRun
import Guest.Functions.KeccakGkr.LoopRuns
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The window's data

The honest data's evaluations: `vtAB_evsT_lengths` (each table's its width), `vtAB_sentW_flatten`,
`vtAB_terms` (the specification's table terms in the window's form). On a memory holding
`verify_tables`' words (`VtMem`), at the oracle's valuation: `vtAB_spRun` (the table sumcheck's last
sponge pointer names the state after its rounds).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure blockSel length_tableWeights)
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut ptr_add cellsList_length)
open Iop
open Common Common.Parameters

@[expose] public section

/-- Lists of lists of the same lengths and the same flattening are equal. -/
theorem vt_flatten_inj : ∀ {A B : List (List E)}, A.map List.length = B.map List.length →
    A.flatten = B.flatten → A = B
  | [], [], _, _ => rfl
  | a :: A, b :: B, hl, hf => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons] at hf
    obtain ⟨e1, e2⟩ := List.append_inj hf hl.1
    rw [e1, vt_flatten_inj hl.2 e2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

section
variable {H : VtHonest}

theorem vtAB_rowsT_length (hr : H.rows.length = 6) : H.rowsT.length = 6 := by
  have hh : H.L.tableLogHeights.length = 6 := vt_tableHeightsOf_length hr
  have hf : H.busH.forms.length = 6 :=
    (vt_forms3_shape H.bc H.lm hr H.weights H.beta H.point (H.xs4.take 2) (H.xs4.getD 2 0)
      (H.xs4.getD 3 0) H.share (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1
  have ht : tables.length = 6 := rfl
  simp only [VtHonest.rowsT, vtRows, List.length_zip, hh, hf, ht, length_tableWeights]
  rfl

/-- **Each table's evaluations are its width.** -/
theorem vtAB_evsT_lengths (h : H.Ok) (hr : H.rows.length = 6) : H.evsT.map List.length = vtWd := by
  have hR := vtAB_rowsT_length hr
  have hl := h.hevl
  rw [hR] at hl
  apply List.ext_getElem (by simp [hl, vtWd])
  intro i h1 h2
  have hi : i < 6 := by simpa [hl] using h1
  rw [List.getElem_map]
  have hz : (H.rowsT[i]'(by omega), H.evsT[i]'(by omega)) ∈ List.zip H.rowsT H.evsT := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hR, hl, hi], by simp⟩
  rw [h.hevw _ hz]
  have e1 : (H.rowsT[i]'(by omega)).1 = tables[i]'(by simp [tables]; omega) := by
    simp [VtHonest.rowsT, vtRows, List.getElem_zip]
  rw [e1, ← List.getD_eq_getElem tables default, vtWd_eq i hi, List.getD_eq_getElem]

theorem vtAB_sentW_flatten (h : H.Ok) : H.sentW = H.evsT.flatten := by
  unfold VtHonest.sentW
  rw [List.flatMap_def]
  congr 1
  exact List.map_snd_zip (by rw [h.hevl])

theorem vtAB_sentW_length (h : H.Ok) (hr : H.rows.length = 6) : H.sentW.length = vtNEv := by
  rw [vtAB_sentW_flatten h, List.length_flatten, vtAB_evsT_lengths h hr]
  rfl

/-- **The evaluations the window reads are the honest ones**, when it reads the proof's. -/
theorem vtAB_evsT_eq (h : H.Ok) (hr : H.rows.length = 6) {σ : Val} (he : vtEvs σ = H.sentW) :
    vtEvsT σ = H.evsT := by
  refine vt_flatten_inj ?_ ?_
  · rw [vtAB_evsT_lengths h hr]
    have e : (List.length ∘ vtEvT σ) = fun t ↦ vtWd.getD t 0 := funext fun t ↦ by simp [vtEvT]
    rw [vtEvsT, List.map_map, e]
    rfl
  · rw [vt_evsT_flatten, he, vtAB_sentW_flatten h]

/-- **The specification's table terms** in the window's form. -/
theorem vtAB_terms (h : H.Ok) : H.terms.1 = (termsPure ((powers H.ξ 5).take 2) ((powers H.ξ 5).drop 2)
    H.pts.reverse (List.zip (vtRows (tableHeightsOf H.rows) (vtAcc2 (layoutOf H.bc H.lm H.rows) H.weights H.beta
      H.point [H.xs4.getD 0 0, H.xs4.getD 1 0] (H.xs4.getD 2 0) (H.xs4.getD 3 0) (H.bcW.getD 0 0)
      (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1 H.point H.pts) H.evsT) 0 0 []).1 := by
  simp only [VtHonest.terms, VtHonest.nC, vt_nConstraints]
  rw [show 2 + nTrees = 5 from rfl]
  simp only [VtHonest.rowsT, VtHonest.busH, vtBus, vtAB_take2 h.hx4]
  rw [show H.L = layoutOf H.bc H.lm H.rows from rfl,
    show (layoutOf H.bc H.lm H.rows).tableLogHeights = tableHeightsOf H.rows from rfl,
    show H.share = H.bcW.getD 0 0 from rfl]

end

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

/-- **The table sumcheck's last sponge pointer** names the state after its rounds. -/
theorem vtAB_spRun (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (σh (.n 2366)) (cellsList (zcRec H.Sz H.target H.xsR H.n).1) := by
  obtain ⟨-, Z⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨-, -, -, -, -, -, -, z66, -⟩ := Z
  rw [z66]
  rcases Nat.eq_zero_or_pos H.n with h0 | h0
  · rw [h0]
    simp only [vtTr, l10Ptr, le_refl, ↓reduceIte]
    exact M.run2330
  · obtain ⟨m, hm⟩ : ∃ m, H.n = m + 1 := ⟨H.n - 1, by omega⟩
    rw [hm]
    simp only [vtTr, l10Ptr, show ¬(m + 1 ≤ 0) by omega, ↓reduceIte, show m + 1 - 0 - 1 = m by omega]
    exact M.loopR (j := m) (by omega)

end

end
end LeanVM.Guest.Functions.Tables
