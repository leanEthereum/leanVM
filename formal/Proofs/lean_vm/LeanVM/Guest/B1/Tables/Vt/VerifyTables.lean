/-
  LeanVM.Guest.B1.Tables.Vt.VerifyTables

  **`verify_tables` is sound**: on a table's reader, under what `verify_sub` establishes, the
  relation gives `TablesOut`.
-/

module

import LeanVM.Guest.B1.Tables.Vt.AsmFinal
import LeanVM.Guest.B1.Tables.Vt.AsmClaims
public import LeanVM.Guest.B1.Tables.Vt.Base
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.SpecLayout
import LeanVM.Guest.B1.Tables.Vt.SpecPhase
public import LeanVM.Guest.B1.Tables.Vt.SpecBus
public import LeanVM.Guest.B1.Tables.Interface
import LeanVM.Guest.B1.Bits.Templates
import LeanVM.Guest.B1.Tables.Vt.ZcRun
import LeanVM.Guest.B1.Tables.Vt.ZcCert
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Tables.Vt.AsmTotals
import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.B1.Tables.Vt.Shared
import LeanVM.Guest.B1.Tables.Vt.Pads
import LeanVM.Guest.B1.Placement.Common
import LeanVM.Protocol.Verifier.EqKernel

/-!
# `verify_tables_holds`

For a bytecode of `2^23` words and a memory image of at most `2^32`
words, on a table's reader of it: the row counts are the ones `table_rows` holds, their heights
the ones `dims_g` holds; from the state the pointer `fs0` names, the five framework words and the
bytecode's value, the table sumcheck's `3n` and the `N_COL_EVALS` evaluations at the cursor run
`tablesSeg` to `vtBus` and the claims, for every check of the bytecode's value it returns (the
batching challenge is a plain squeeze); the bus's values are in `claim_pool`, the
tables' read in place (`col_eval_words`); `TCtx` holds of them; and the function returns a pointer
to the state after the challenge of `keccak_claims`, the cursor past the words, `g^n`, the bytecode's
value, the challenge and `col_eval_words`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure)

@[expose] public section

theorem vt_fs_nil (s : Fs) (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s; simp_all

/-- **The public input's line**: the public input's block reads the two words' limbs at the point's
first coordinate (`vtInput`); a digest half's top limb is zero. -/
theorem vt_piLine {rd : Reader} {σ : Val} (h : VtH rd σ) {pi : Digest256}
    (hpi : (σ (.n (val% «verify_tables» "pi_0")), σ (.n (val% «verify_tables» "pi_1"))) = digestHalves pi) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (h1 : 0 < point.length) :
    [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] = vtInput pi point := by
  obtain ⟨_, s6⟩ := h.sliceAt (pos% «verify_tables» "lo[0]@1") (splitLimbsT (.n (val% «verify_tables» "pi_0")) (val% «verify_tables» "lo[0]@1")) (by decide +kernel)
  obtain ⟨_, s7⟩ := h.sliceAt (pos% «verify_tables» "lo[0]@2") (splitLimbsT (.n (val% «verify_tables» "pi_1")) (val% «verify_tables» "lo[0]@2")) (by decide +kernel)
  rw [holds_splitLimbsT] at s6 s7
  obtain ⟨⟨-, l6, -, -, h6⟩, -⟩ := s6
  obtain ⟨⟨-, l7, -, -, h7⟩, -⟩ := s7
  have z0 := h.atomAt (pos% «verify_tables» "pi_z") (.load (.n (val% «verify_tables» "pi_z")) (.n (val% «verify_tables» "zeta")) 0) (by decide +kernel)
  have a0 := h.atomAt (pos% «verify_tables» "pi_s[0]") (.add (.n (val% «verify_tables» "pi_s[0]")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "lo[0]@2"))) (by decide +kernel)
  have a1 := h.atomAt (pos% «verify_tables» "pi_t[0]") (.mul (.n (val% «verify_tables» "pi_t[0]")) (.n (val% «verify_tables» "pi_z")) (.n (val% «verify_tables» "pi_s[0]"))) (by decide +kernel)
  have a2 := h.atomAt (pos% «verify_tables» "pi_line[0]") (.add (.n (val% «verify_tables» "pi_line[0]")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "pi_t[0]"))) (by decide +kernel)
  have b0 := h.atomAt (pos% «verify_tables» "pi_s[1]") (.add (.n (val% «verify_tables» "pi_s[1]")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@2"))) (by decide +kernel)
  have b1 := h.atomAt (pos% «verify_tables» "pi_t[1]") (.mul (.n (val% «verify_tables» "pi_t[1]")) (.n (val% «verify_tables» "pi_z")) (.n (val% «verify_tables» "pi_s[1]"))) (by decide +kernel)
  have b2 := h.atomAt (pos% «verify_tables» "pi_line[1]") (.add (.n (val% «verify_tables» "pi_line[1]")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "pi_t[1]"))) (by decide +kernel)
  have c0 := h.atomAt (pos% «verify_tables» "pi_line[2]") (.const (.n (val% «verify_tables» "pi_line[2]")) (word 0 0)) (by decide +kernel)
  simp only [Atom.Holds] at z0 a0 a1 a2 b0 b1 b2 c0
  have ez : σ (.n (val% «verify_tables» "pi_z")) = point.headD 0 := by
    cases point with
    | nil => simp at h1
    | cons z zs => exact loadHolds_unique z0 (by simpa using hz 0 h1)
  have h2 : (digestHalves pi).1.limb 2 = 0 ∧ (digestHalves pi).2.limb 2 = 0 := by simp [digestHalves]
  rw [← hpi] at h2
  rw [vtInput, ← ez, ← hpi]
  simp only [List.map_cons, List.map_nil, h2.1, h2.2, ofK_zero, mul_zero, add_zero,
    a2, a1, a0, b2, b1, b0, c0, word_zero, ← l6, ← l7, ← h6, ← h7]
  refine List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, rfl⟩⟩

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **`verify_tables` is sound**, on a table's reader of a memory image, for a bytecode of `2^23`
words. -/
theorem verify_tables_holds {rd : Reader} (hrd : rd = Lm.read) (bc : List K)
    (hbc : bc.length = 2 ^ 23) : verify_tables_Spec bc rd := by
  intro pi lm slots point values args rets hpre hrel
  obtain ⟨σ, hargs, h, hrets⟩ := vt_unfold hrel
  subst hargs hrets
  rw [show (List.range 16).map (fun k ↦ σ (.n k)) = [σ (.n (val% «verify_tables» "sp@1")), σ (.n (val% «verify_tables» "cursor@1")), σ (.n (val% «verify_tables» "pi_0")), σ (.n (val% «verify_tables» "pi_1")), σ (.n (val% «verify_tables» "zeta")), σ (.n (val% «verify_tables» "g_bus_mu")), σ (.n (val% «verify_tables» "dims_g")), σ (.n (val% «verify_tables» "table_rows")), σ (.n (val% «verify_tables» "g_squares")), σ (.n (val% «verify_tables» "fp_w")), σ (.n (val% «verify_tables» "beta")), σ (.n (val% «verify_tables» "claim_pool")), σ (.n (val% «verify_tables» "chi")), σ (.n (val% «verify_tables» "idxc_tab")), σ (.n (val% «verify_tables» "gkr_leaves")), σ (.n (val% «verify_tables» "stream"))] from rfl] at hpre ⊢
  rw [show vtRets.map σ = [σ (.n (val% «verify_tables» "s73#0")), σ (.n (val% «verify_tables» "s73#0[1]")), σ (.n (val% «verify_tables» "s73#0[2]")), σ (.n (val% «verify_tables» "s73#0[3]")), σ (.n (val% «verify_tables» "s73#0[4]")), σ (.n (val% «verify_tables» "s73#0[5]"))] from rfl]
  obtain ⟨hpi, hz, hmu, hml, hlm1, hlm, ⟨ds, hdsl, hdims⟩, hE, hsl, hW, hidxc, hvl, hvals⟩ :=
    hpre
  intro S0 hS0
  set weights := eqKernel slots with hwd
  have hwl16 : weights.length = 16 := by rw [hwd, eqKernel_length, hsl]; rfl
  -- the tables' heights and row counts
  have hpads := vt_pads hμ Lm hrd σ h
  obtain ⟨tf, htf⟩ := tb_exists_fun_of_forall (α := ℕ × ℕ) (n := 6)
    (P := fun t p ↦ ∃ zs : List E, p.1 < 31 ∧ LoadHolds rd (σ (.n (val% «verify_tables» "dims_g"))) (t + 1) (gen ^ p.1) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "table_rows"))) t (eOfNat p.2) ∧ p.2 ≤ 2 ^ p.1 ∧ zs.length = p.1 ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) zs ∧ σ (.n (vtPadV t)) = paddingWeight zs p.2 ∧
      p.1 = max (log2Ceil p.2) (tableLogFloors.getD t 0))
    (fun t ht ↦ by
      obtain ⟨τ, n, zs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpads t ht
      exact ⟨(τ, n), zs, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  set rows : List ℕ := (List.range 6).map fun t ↦ (tf t).2 with hrowsD
  have hr : rows.length = 6 := by simp [hrowsD]
  have hRw : ∀ t < 6, vtRw rows t = (tf t).2 := fun t ht ↦ by
    simp [vtRw, hrowsD, List.getD_eq_getElem?_getD, ht]
  have hHt : ∀ t < 6, vtHt rows t = (tf t).1 := fun t ht ↦ by
    obtain ⟨_, -, -, -, -, -, -, -, he⟩ := htf t ht
    rw [he, vtHt, tableHeightsOf, List.getD_eq_getElem _ _ (by simp [hr, tableLogFloors]; omega)]
    simp only [List.getElem_zipWith]
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, ← vtRw, hRw t ht]
  have hτ31 : ∀ t < 6, vtHt rows t < 31 := fun t ht ↦ by
    rw [hHt t ht]; exact (htf t ht).choose_spec.1
  have hτ : ∀ t < 6, vtHt rows t < 33 := fun t ht ↦ by have := hτ31 t ht; omega
  have hdim : ∀ t < 6, LoadHolds rd (σ (.n (val% «verify_tables» "dims_g"))) (t + 1) (gen ^ vtHt rows t) := fun t ht ↦ by
    rw [hHt t ht]; exact (htf t ht).choose_spec.2.1
  -- the dims and kappa_base
  have hds : ds = (vtTauList (vtHt rows)).map (gen ^ ·) := by
    apply List.ext_getElem (by simp [hdsl, vtTauList])
    intro i h1 h2
    have hi : i < 6 := by rw [hdsl] at h1; exact h1
    have := loadHolds_unique (hdims (i + 1) (by simp; omega)) (hdim i hi)
    simp only [List.getElem_cons_succ] at this
    rw [this]
    simp [vtTauList]
  rw [hds] at hdims
  have hkb : ∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) =
      gen ^ ([0, lm] ++ vtTauList (vtHt rows)).getD i 0 := by
    obtain ⟨k0, kl⟩ := vt_kb h
    intro i hi
    rcases i with _ | i
    · simpa using k0
    · rw [show (val% «verify_tables» "kb[0]") + (i + 1) = (val% «verify_tables» "kb[1]") + i by omega,
        loadHolds_unique (kl i (by omega)) (hdims i (by simp [vtTauList, nTables]; omega))]
      rcases i with _ | i
      · simp
      · simp only [List.getElem_cons_succ, List.getElem_map, List.cons_append, List.nil_append,
          List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ (by simp [vtTauList, nTables]; omega)]
  have hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ vtHt rows t :=
    fun t ht => by
      have := hkb (2 + t) (by omega)
      rwa [show (val% «verify_tables» "kb[0]") + (2 + t) = (val% «verify_tables» "kb[2]") + t by omega,
        Nat.add_comm 2 t, vt_tau_getD lm _ ht] at this
  -- the round count
  obtain ⟨n, hgn, hτn, hτex, hnm⟩ := vt_zc_n hμ Lm hrd h hτ hkbt hml hmu
  -- the sponge's chain: the fresh words and xi, the table sumcheck, the evaluations
  set L := layoutOf bc lm rows with hL
  obtain ⟨hfr, hxi, hS5, hpend5⟩ := vt_fresh h hS0
  set s0 := vtFreshFs S0 σ with hs0
  obtain ⟨hT, xs, pts, claimN, SN, hrun, hSN, hxs, hxl, hpl, h2647, h2648, hchi, hcprod, hpeq⟩ :=
    vt_zc_run h (n := n) (by omega) hgn hS5
  obtain ⟨hrm, hSF, hcur', hgz, hbvr, hrmr, hcew⟩ := vt_ret h (vt_cap_capOf h.toF hSN)
  -- the GKR leaves
  have hv3 : values = [σ (.n (val% «verify_tables» "s32.u0.s5#0")), σ (.n (val% «verify_tables» "s32.u1.s5#0")), σ (.n (val% «verify_tables» "s32.u2.s5#0"))] := by
    have l0 := h.atomAt (pos% «verify_tables» "s32.u0.s5#0") (.load (.n (val% «verify_tables» "s32.u0.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 0) (by decide +kernel)
    have l1 := h.atomAt (pos% «verify_tables» "s32.u1.s5#0") (.load (.n (val% «verify_tables» "s32.u1.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 1) (by decide +kernel)
    have l2 := h.atomAt (pos% «verify_tables» "s32.u2.s5#0") (.load (.n (val% «verify_tables» "s32.u2.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 2) (by decide +kernel)
    simp only [Atom.Holds] at l0 l1 l2
    refine tbReadsAt_unique hvals (fun k hk ↦ ?_) (by simp [hvl, nTrees])
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact l0
    · exact l1
    · exact l2
  -- the padding weights
  have hpw : ∀ t < 6, σ (.n (vtPadV t)) =
      paddingWeight (point.take (vtHt rows t)) (vtRw rows t) := fun t ht ↦ by
    obtain ⟨zs, -, -, -, -, hzl, hzr, hpwz, -⟩ := htf t ht
    have hle : (tf t).1 ≤ point.length := by have := hτn t ht; rw [hHt t ht] at this; omega
    rw [hpwz, hHt t ht, hRw t ht, tbReadsAt_unique hzr (tbReadsAt_take hz (tf t).1) (by simp; omega)]
  -- the totals and the bus
  obtain ⟨T0, T1, T2⟩ := vt_asm_totals hμ Lm hrd h hbc hz hmu hml hE hidxc hlm hr hτ hkb hwl16 hW hpw
  set bus := vtBus L weights (σ (.n (val% «verify_tables» "beta"))) point values [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4")))
    (σ (.n (val% «verify_tables» "x@5"))) slots (σ (.n (val% «verify_tables» "x@6"))) with hbus
  have hforms : bus.forms = (vtAcc2 L weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0"))) (σ (.n (val% «verify_tables» "s32.u2.s5#0")))).1 := by
    simp only [hbus, vtBus, hv3, List.getD_cons_zero, List.getD_cons_succ]
  have hF7 : (vtAcc2 L weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")), σ (.n (val% «verify_tables» "pi_line[2]"))] [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0"))) (σ (.n (val% «verify_tables» "s32.u2.s5#0")))).1.length = 6 := (vt_forms3_shape bc lm hr weights _ point _ _ _ _ _ _ _ _).1
  set evs : List (List E) := vtEvsT σ with hevs
  have hRl : (vtRows (tableHeightsOf rows) bus.forms point pts).length = 6 := by
    simp [vtRows, List.length_zip, vt_tableHeightsOf_length hr, hforms, hF7,
      LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, tables]
  have A_len : evs.length = (vtRows (tableHeightsOf rows) bus.forms point pts).length := by
    rw [hRl, vtEvsT_length]
  have hchiR : ReadsAt rd (σ (.n (val% «verify_tables» "chi"))) pts.reverse := by
    intro k hk
    simp only [List.length_reverse, hpl] at hk
    have := hchi (n - 1 - k) (by omega)
    rw [show n - 1 - (n - 1 - k) = k by omega, List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_reverse]
    convert this using 2
    omega
  have A_w : ∀ p ∈ List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs,
      p.2.length = p.1.1.width :=
    vt_evsT_widths σ (List.zip (tableHeightsOf rows) (List.zip bus.forms
      (tableWeights (tableHeightsOf rows) point pts.reverse)))
  have A_flat : (List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs).flatMap (·.2) =
      vtEvs σ := by
    refine vt_evsT_read σ _ ?_
    simp only [vtRows]
    rw [List.map_fst_zip (by simp [vt_tableHeightsOf_length hr, hforms, hF7,
      LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, tables])]
  have hpts : (termsPure (powers (σ (.n (val% «verify_tables» "challenge@1"))) nTrees) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs) 0 []).1 =
      σ (.n (val% «verify_tables» "claim")) := by
    rw [hforms]
    exact vt_asm_final hμ Lm hrd h bc hbc hz hmu hml hE hidxc hlm hr hτ hkb hwl16 hW hgn hτn hnm hpl
      hcprod hpeq hchi
  -- the table phase
  have hξ : s0.squeeze.1 = σ (.n (val% «verify_tables» "challenge@1")) := hxi.symm
  have htot : bus.totals = [σ (.n (val% «verify_tables» "bus_table_total[0]")), σ (.n (val% «verify_tables» "bus_table_total[1]")),
      σ (.n (val% «verify_tables» "bus_table_total[2]"))] := by
    simp only [hbus, vtBus, hv3, List.getD_cons_zero, List.getD_cons_succ]
    rw [T0, T1, T2]
  have htarget : dot (powers s0.squeeze.1 nTrees) bus.totals =
      σ (.n (val% «verify_tables» "bus_target@3")) := by
    rw [hξ, vt_powers, htot, hT]
    simp only [dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil]
    ring
  have hn : L.tableLogHeights.foldl max 0 = n := vt_foldl_max hr hτn hτex
  have hsc : RunsTo (sumcheck (dot (powers s0.squeeze.1 nTrees) bus.totals) 4
      (List.replicate n none)) s0.squeeze.2 xs (pts, claimN)
      ⟨SN, []⟩ := by
    rw [htarget, vt_fs_nil _ hpend5]; exact hrun
  have hfin' : (termsPure (powers s0.squeeze.1 nTrees) pts.reverse
      (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs) 0 []).1 = claimN := by
    rw [hξ, ← h2648]
    exact hpts
  have A_flat' : (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs).flatMap (·.2) =
      vtEvs σ := A_flat
  have hTP := vt_tablePhase_run L bus s0 hn hsc evs A_len A_w hfin'
  rw [A_flat', show (⟨SN, []⟩ : Fs).absorbAll (vtEvs σ) dsObserve = vtEvalFs SN σ from rfl] at hTP
  set tclaims := (termsPure (powers s0.squeeze.1 nTrees) pts.reverse
      (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs) 0 []).2 with htc
  have hAC := vt_asm_claims hμ Lm hrd h hbc hz hmu hml hE hidxc hlm hr hτ hkb hgn hnm hτn hpl hchi
    bus rfl (powers s0.squeeze.1 nTrees) bus.forms (by rw [hforms]; exact hF7)
  have hin : [σ (.n (val% «verify_tables» "pi_line[0]")), σ (.n (val% «verify_tables» "pi_line[1]")),
      σ (.n (val% «verify_tables» "pi_line[2]"))] = vtInput pi point := vt_piLine h hpi hz (vt_sels hμ Lm hrd h hz hmu hml hE hidxc hlm hτ hkb).1
  have hcl : bus.claims ++ tclaims = vtAllClaims bc lm rows point pts
      (powers s0.squeeze.1 nTrees) bus.forms σ := by
    rw [htc]
    rfl
  refine ⟨vtFreshWords σ ++ (xs ++ vtEvs σ), vtEvalFs SN σ, (vtEvalFs SN σ).squeeze.2.state, rows, bus,
    bus.claims ++ tclaims, hr, ?rowsRead, ?dimsRead, ?h31, ?xsRead, rfl, ?run, ?sq, ?len,
    ?pool, ?cew, ?tctx, ?tok, ?cur⟩
  case rowsRead =>
    intro t ht
    have ht7 : t < 6 := by simpa [hr] using ht
    obtain ⟨_, -, -, h3, -⟩ := htf t ht7
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem _ 0 (by omega), ← vtRw, hRw t ht7]
    exact h3
  case dimsRead => rwa [vt_tableHeights_eq hr]
  case h31 =>
    intro x hx
    rw [vt_tableHeights_eq hr] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hτ31 t (List.mem_range.mp ht)
  case xsRead =>
    refine vt_readsAt_append hfr (vt_readsAt_append ?_ ?_)
    · rw [show (vtFreshWords σ).length = 6 from rfl]; exact hxs
    · intro k hk
      simp only [vtEvs, List.length_map, List.length_range] at hk
      simp only [vtEvs, List.getElem_map, List.getElem_range]
      rw [show (vtFreshWords σ).length = 6 from rfl, hxl, ← h2647]
      exact (vt_eval h.toF hk).1
  case run =>
    intro ev hev
    have hbv : BytecodeAt ev L.bytecode (point.take L.logBytecode ++ slots) (σ (.n (val% «verify_tables» "x@6"))) := by
      rw [← hbvr]; exact hev
    have hBR := vt_busRest_run ev L pi slots (σ (.n (val% «verify_tables» "beta"))) point values [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] rfl
      (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@6"))) ⟨S0, []⟩ hbv
    rw [← hin] at hBR
    unfold tablesSeg
    exact RunsTo.of_eq (hBR.bind (hTP.bind (runsTo_ret _ _))) rfl
      (by simp [vtFreshWords]) (by simp only [hbus, htc, ← hwd]) rfl
  case sq =>
    exact Prod.ext (by rw [hrmr, hrm]) (vt_fs_nil _ rfl)
  case len => rw [hcl]; exact hAC.1
  case pool => rw [hcl]; exact hAC.2.1
  case cew => rw [hcl, hcew]; exact hAC.2.2.1
  case tctx => rw [hcl, hgz]; exact hAC.2.2.2
  case tok => exact hSF
  case cur =>
    rw [hcur', h2647]
    simp only [List.length_append, vtEvs, List.length_map, List.length_range, hxl,
      show (vtFreshWords σ).length = 6 from rfl, pow_add]
    ring

end

end
end LeanVM.Guest.B1.Tables
