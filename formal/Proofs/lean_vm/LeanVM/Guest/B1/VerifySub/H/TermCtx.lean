/-
  LeanVM.Guest.B1.VerifySub.H.TermCtx

  What `check_opening_terminal` takes of an honest child's claims: `verify_tables`' context
  (`TCtx`) on a memory holding the bus point and `chi`.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Claims
import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.H.Vt
public import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.Guest.LitRef

/-!
# The terminal's context

`ptsP H j`: honest claim `j`'s point (the bus point cut to `logMemory` four times, to `19` once,
`chi` cut to evaluation `j - 5`'s table's height, the public input's point); `vtH_ptsP`: the
honest claims' points are those. `vtH_tctx`: on a memory holding the bus point at `zeta` and `chi`'s words,
`TCtx` holds of the honest layout, bus result and claims (each pooled claim's point has the low
dimension `claimLowDim` the terminal derives from `kappa_base`). `ChildSegs.H_tctx`: the same on an
honest child's segments; `ChildSegs.nT_le`: the table sumcheck has at most `30` rounds.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem claimKappa_code : ∀ j < nPooled, claimKappaAdj j = (if j = 4 then 19 else 0) ∧
    claimKappaSrc.getD j 0 = (if j < 4 then 1 else if j = 4 then 0 else vsEvTab (j - 5) + 2) := by
  decide +kernel

theorem nClaims_eq : nClaims = lit% Tables.nClaims := by decide +kernel

namespace VtHonest

/-- Honest claim `j`'s point. -/
noncomputable def ptsP (H : VtHonest) (j : ℕ) : List E :=
  if j < 4 then H.point.take H.lm else if j = 4 then H.point.take 19
  else if j < lit% Tables.nPooled then H.chiW.take (vtHt H.rows (vsEvTab (j - 5)))
  else H.rm :: List.replicate ((H.L.placement memory0).variableCount - 1) 0

variable {H : VtHonest}

theorem vtH_ptsP (h : H.Ok) (hr : H.rows.length = 6) (hbc : H.bc.length = 2 ^ 23) :
    H.claims.map (·.point) = (List.range lit% Tables.nClaims).map H.ptsP := by
  rw [vtH_points h hr hbc]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_map, List.getElem_range, ptsP]
  by_cases hj3 : j < 4
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    simp only [hj3, ↓reduceIte]
    interval_cases j <;> rfl
  by_cases hj4 : j = 4
  · subst hj4
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
    simp
  by_cases hjp : j < lit% Tables.nPooled
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      List.getElem_map, List.getElem_range, hj3, hj4, hjp, ↓reduceIte]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_replicate, hj3, hj4, hjp, ↓reduceIte]

theorem take_self_len (l : List E) (k : ℕ) : l.take k = l.take (l.take k).length := by
  rw [List.length_take]; exact List.take_eq_take_min

theorem chiW_length (H : VtHonest) : H.chiW.length = H.n := by
  simp [VtHonest.chiW, zcChis, zcRkW]

theorem vsEvTab_lt : ∀ k < lit% Tables.nColEvals, vsEvTab k < 6 := by decide +kernel

theorem n_ge (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) : vtHt H.rows t ≤ H.n :=
  (List.foldl_max_ge (tableHeightsOf H.rows) 0).2 _ (by
    rw [vt_tableHeights_eq hr]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

theorem vtH_n_ex (hr : H.rows.length = 6) : ∃ t < 6, vtHt H.rows t = H.n := by
  rcases List.foldl_max_mem (tableHeightsOf H.rows) 0 with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := n_ge hr (H := H) (t := 0) (by norm_num)
    have e : H.n = 0 := h
    omega
  · rw [vt_tableHeights_eq hr] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    refine ⟨t, List.mem_range.mp ht, ?_⟩
    show vtHt H.rows t = (tableHeightsOf H.rows).foldl max 0
    rw [vt_tableHeights_eq hr]; exact e

/-- **Each pooled honest claim's point has its low dimension.** -/
theorem ptsP_length (hr : H.rows.length = 6) (hlmμ : H.lm ≤ H.point.length)
    (h19 : 19 ≤ H.point.length) {j : ℕ} (hj : j < nPooled) :
    (H.ptsP j).length = claimLowDim H.lm (tableHeightsOf H.rows) j := by
  obtain ⟨hadj, hsrc⟩ := claimKappa_code j hj
  have hj' : j < lit% Tables.nPooled := by rw [show nPooled = nClaims - 3 from rfl, nClaims_eq] at hj; exact hj
  unfold claimLowDim ptsP
  rw [hsrc, hadj]
  by_cases hj4 : j < 5
  · by_cases hj3 : j < 4
    · simp [hj3, show j ≠ 4 by omega, min_eq_left hlmμ]
    · simp [show j = 4 by omega, min_eq_left h19]
  · have ht := vsEvTab_lt (j - 5) (by omega)
    have hn := n_ge hr (H := H) ht
    simp only [show ¬ j < 4 by omega, show j ≠ 4 by omega, hj', ↓reduceIte, List.length_take, chiW_length,
      min_eq_left hn, Nat.add_zero, List.getD_cons_succ]
    rfl

/-- **`verify_tables`' context, honestly.** -/
theorem vtH_tctx (h : H.Ok) (hr : H.rows.length = 6) (hbc : H.bc.length = 2 ^ 23)
    (hlmμ : H.lm ≤ H.point.length) (h19 : 19 ≤ H.point.length)
    (hτμ : ∀ t < 6, vtHt H.rows t ≤ H.point.length) {rd : Reader} {zeta chi : E}
    (hz : ReadsAt rd zeta H.point) (hc : ReadsAt rd chi H.chiW) :
    TCtx rd H.L H.bus H.claims [zeta, chi, H.rm, gen ^ H.point.length, gen ^ H.n] := by
  have hbus : H.bus = H.busH := (vt_spec h).2.1
  have hcol : H.claims.map (·.column) = claimColumns := vtH_columns h hr
  have hl : H.claims.length = nClaims := by
    rw [← List.length_map (f := (·.column)), hcol]; decide +kernel
  have hN : nPooled = lit% Tables.nPooled := by rw [show nPooled = nClaims - 3 from rfl, nClaims_eq]
  obtain ⟨t, ht, htn⟩ := vtH_n_ex hr
  refine ⟨H.chiW, by rw [hbus]; exact hz, by rw [hbus]; rfl, hc, by rw [chiW_length],
    by rw [chiW_length, hbus, ← htn]; exact hτμ t ht, hl, hcol, fun j p hp ↦ ?_⟩
  rw [vtH_ptsP h hr hbc, List.getElem?_map] at hp
  have hj : j < lit% Tables.nClaims := by
    by_contra hn; rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at hp; simp at hp
  rw [List.getElem?_range hj] at hp
  simp only [Option.map_some, Option.some.injEq] at hp
  subst hp
  rw [hbus, hN, show nBusClaims = 5 by decide +kernel]
  refine ⟨fun hj2 ↦ ptsP_length hr hlmμ h19 (by rw [hN]; exact hj2), fun hj5 ↦ ?_, fun hj5 hj2 ↦ ?_,
    fun hj2 ↦ ?_⟩
  · show H.ptsP _ = H.point.take (H.ptsP _).length
    unfold ptsP
    by_cases hj3 : j < 4
    · simp only [hj3, ↓reduceIte]; exact take_self_len _ _
    · simp only [show j = 4 by omega, ↓reduceIte]; exact take_self_len _ _
  · unfold ptsP
    simp only [show ¬ j < 4 by omega, show j ≠ 4 by omega, hj2, ↓reduceIte]
    exact take_self_len _ _
  · unfold ptsP
    simp only [show ¬ j < 4 by omega, show j ≠ 4 by omega, show ¬ j < lit% Tables.nPooled by omega, ↓reduceIte]

end VtHonest

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The table sumcheck has at most `30` rounds. -/
theorem nT_le (hbl : bytecode.length = 2 ^ 23) : S.nT ≤ 30 := by
  rcases List.foldl_max_mem S.hs 0 with h | h
  · show S.hs.foldl max 0 ≤ 30
    omega
  · have := (S.hs_bounds hbl).1 _ h
    show S.hs.foldl max 0 ≤ 30
    omega

/-- **`verify_tables`' context on an honest child**, on a memory holding the bus point at `zeta`
and `chi`'s words. -/
theorem H_tctx (hbl : bytecode.length = 2 ^ 23) {rd : Reader} {zeta chi : E}
    (hz : LeanVM.Guest.B1.ReadsAt rd zeta S.rG.2.1) (hc : LeanVM.Guest.B1.ReadsAt rd chi S.H.chiW) :
    Tables.TCtx rd S.layout S.bus S.claims [zeta, chi, S.H.rm, gen ^ S.d, gen ^ S.nT] := by
  obtain ⟨-, h4, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨h, -, -, -⟩ := S.H_run (by rw [h4])
  have hp : S.H.point.length = S.d := hpl
  have hpT : S.pushT = pushTot S.logMem (Tables.tableHeightsOf S.rowsN) := rfl
  have hge := pushTot_ge S.logMem (heights_length6 S.rowsN S.hrowsL)
  have hd := S.d_eq hbl
  have hlm : S.logMem ≤ S.d := by
    rw [hd]; exact (lt_log2Ceil_iff.2 (by rw [hpT]; omega)).le
  have hge19 : 2 ^ 19 < pushTot S.logMem (Tables.tableHeightsOf S.rowsN) := by
    generalize 2 ^ S.logMem = x at hge; omega
  have h19 : 19 ≤ S.d := by
    rw [hd]; exact (lt_log2Ceil_iff.2 (by rw [hpT]; exact hge19)).le
  have e := Tables.VtHonest.vtH_tctx h S.hrowsL hbl (by rw [hp]; exact hlm) (by rw [hp]; exact h19)
    (fun t ht ↦ by rw [hp, hd]; exact height_le_depth S.logMem (heights_length6 S.rowsN S.hrowsL) ht) hz hc
  have hL : S.H.L = S.layout := S.hlayout.symm
  rw [hL, hp] at e
  exact e

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
