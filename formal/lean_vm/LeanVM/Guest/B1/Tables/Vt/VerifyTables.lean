/-
  LeanVM.Guest.B1.Tables.Vt.VerifyTables

  **`verify_tables` is sound**: on a table's reader, under what `verify_sub` establishes, the
  relation gives `TablesOut`.
-/

module

import LeanVM.Guest.B1.Tables.Vt.AsmFinal
import LeanVM.Guest.B1.Tables.Vt.AsmClaims
import LeanVM.Guest.B1.Tables.Vt.BcShare
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.SpecLayout
import LeanVM.Guest.B1.Tables.Vt.SpecPhase
public import LeanVM.Guest.B1.Tables.Vt.SpecBus
public import LeanVM.Guest.B1.Tables.Interface
import LeanVM.Guest.B1.Tables.Vt.ZcRun
import LeanVM.Guest.B1.Tables.Vt.ZcCert
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.Guest.B1.Tables.Vt.AsmTotals
import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.B1.Tables.Vt.Shared
import LeanVM.Guest.B1.Tables.Vt.Pads
import LeanVM.Guest.B1.Placement.Common
import LeanVM.Guest.B1.Bits.Grind

/-!
# `verify_tables_holds`

For a bytecode of `2^23` words and a memory image of at least `2^winTabBits` and at most `2^32`
words, on a table's reader of it: the row counts are the ones `table_rows` holds, their heights
the ones `dims_g` holds; `bc_point` holds the slot sumcheck's four challenges; from the state the
token `fs0` names, the seven framework and bytecode-share words, the share's other seven, the
batching challenge's nonce, the table sumcheck's `3n` and the `N_COL_EVALS` evaluations at the cursor run
`tablesSeg` to `vtBus` and the claims, for every check of the bytecode's value it returns; the
bus's and the public input's values are in `claim_pool`, the tables' read in place
(`col_eval_words`); `TCtx` holds of them; and the function returns the token of the state after the
public input's challenge, the cursor past the words, `g^n`, the bytecode's value, the challenge
and `col_eval_words`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure RowOk sentOf)

@[expose] public section

theorem vt_fs_nil (s : Fs) (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s; simp_all

section
variable {μ : ℕ} (hμ : μ ≤ 32) (hμw : winTabBits ≤ μ) (Lm : MemoryImage μ)
include hμ hμw

/-- **`verify_tables` is sound**, on a table's reader of a memory image, for a bytecode of `2^23`
words. -/
theorem verify_tables_holds {rd : Reader} (hrd : rd.read = Lm.read) (bc : List K)
    (hbc : bc.length = 2 ^ 23) : verify_tables_Spec bc rd := by
  intro pi lm weights point values args rets hpre hrel
  obtain ⟨σ, hargs, h, hrets⟩ := vt_unfold hrel
  subst hargs hrets
  rw [show (List.range 18).map (fun k ↦ σ (.n k)) = [σ (.n (val% «verify_tables» "fs0")), σ (.n (val% «verify_tables» "cursor@1")), σ (.n (val% «verify_tables» "pi_0")), σ (.n (val% «verify_tables» "pi_1")), σ (.n (val% «verify_tables» "zeta")), σ (.n (val% «verify_tables» "g_bus_mu")), σ (.n (val% «verify_tables» "dims_g")), σ (.n (val% «verify_tables» "table_rows")), σ (.n (val% «verify_tables» "g_squares")), σ (.n (val% «verify_tables» "fp_w")), σ (.n (val% «verify_tables» "beta")), σ (.n (val% «verify_tables» "claim_pool")), σ (.n (val% «verify_tables» "chi")), σ (.n (val% «verify_tables» "idxc_tab")), σ (.n (val% «verify_tables» "gkr_leaves")), σ (.n (val% «verify_tables» "tabs")), σ (.n (val% «verify_tables» "bc_point")), σ (.n (val% «verify_tables» "stream"))] from rfl] at hpre ⊢
  rw [show vtRets.map σ = [σ (.n (val% «verify_tables» "s86#0")), σ (.n (val% «verify_tables» "s86#0[1]")), σ (.n (val% «verify_tables» "s86#0[2]")), σ (.n (val% «verify_tables» "s86#0[3]")), σ (.n (val% «verify_tables» "s86#0[4]")), σ (.n (val% «verify_tables» "s86#0[5]"))] from rfl]
  obtain ⟨hpi, hz, hmu, hml, hlm1, hlm, ⟨ds, hdsl, hdims⟩, hE, htabs, hwl, hW, hidxc, hvl, hvals⟩ :=
    hpre
  intro hf hrows S0 hS0
  have hwl16 : weights.length = 16 := by rw [hwl]; rfl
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
  -- the token chain: the fresh words, the bytecode share, xi, the table sumcheck, the evaluations
  set L := layoutOf bc lm rows with hL
  have hlb : L.logBytecode = 19 := vt_layout_logBytecode bc lm rows hbc
  have hgc : GcSoundOn rd vtXiBits :=
    gcSoundOn_image hμ (by simp only [winTabBits] at hμw; omega) Lm hrd (by decide)
  have hwin : WinTabs rd (σ (.n (val% «verify_tables» "tabs"))) := by rw [htabs]; exact hE.2.2.2
  obtain ⟨hfr, -, -, -, -, -⟩ := vt_fresh hf hrows h hS0
  obtain ⟨ys, S4, hysl, hys, hbcp, hcur4, hS4, hpv, hsh⟩ :=
    vt_bc hf hrows h hwl16 hW (point.take L.logBytecode) hS0
  obtain ⟨hnc, hok, hxi, hS5, hpend5⟩ := vt_xi hf hrows hgc h hwin hS4 hpv
  set s0 := vtXiFs S4 σ with hs0
  set nc := vtXiNonce σ with hnc'
  obtain ⟨hT, xs, pts, claimN, SN, hrun, hSN, hxs, hxl, hpl, h2647, h2648, hchi, hcprod, hpeq⟩ :=
    vt_zc_run hf hrows h (n := n) (by omega) hgn hS5
  obtain ⟨hrm, hSF, hcur', hgz, hbvr, hrmr, hcew, h223, h224⟩ := vt_pi hf hrows h hSN
  -- the GKR leaves
  have hv3 : values = [σ (.n (val% «verify_tables» "s47.u0.s5#0")), σ (.n (val% «verify_tables» "s47.u1.s5#0")), σ (.n (val% «verify_tables» "s47.u2.s5#0"))] := by
    have l0 := h.atomAt 1733 (.load (.n (val% «verify_tables» "s47.u0.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 0) (by decide +kernel)
    have l1 := h.atomAt 1779 (.load (.n (val% «verify_tables» "s47.u1.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 1) (by decide +kernel)
    have l2 := h.atomAt 1821 (.load (.n (val% «verify_tables» "s47.u2.s5#0")) (.n (val% «verify_tables» "gkr_leaves")) 2) (by decide +kernel)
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
  set slots := vtBcSlots σ with hslots
  set bus := vtBus L weights (σ (.n (val% «verify_tables» "beta"))) point values [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3")))
    (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) slots (σ (.n (val% «verify_tables» "x@8"))) with hbus
  have hforms : bus.forms = (vtAcc2 L weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0"))) (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1 := by
    simp only [hbus, vtBus, hv3, List.getD_cons_zero, List.getD_cons_succ]
  have hF7 : (vtAcc2 L weights (σ (.n (val% «verify_tables» "beta"))) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0"))) (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1.length = 6 := (vt_forms3_shape bc lm hr weights _ point _ _ _ _ _ _ _).1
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
  -- KECCAK's row index, the one evaluation not read
  have hidx : σ (.n (val% «verify_tables» "col_evals[105]")) = indexMle (pts.reverse.take (vtHt rows 5)) := by
    have d := h.dispatchAt 3814 (.n ((val% «verify_tables» "kb[2]") + 5)) vtImNames
      [.n (val% «verify_tables» "chi")] [.n (val% «verify_tables» "col_evals[105]")] (by decide +kernel)
    exact vt_index_arm hchiR (by rw [List.length_reverse, hpl]; exact hτn 5 (by norm_num))
      (by have := hτ 5 (by norm_num); omega) (hkbt 5 (by norm_num)) d
  have A_w : ∀ p ∈ List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs,
      RowOk pts.reverse p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi7 : i < 6 := by simp only [List.length_zip, hRl] at hi; omega
    have hw := vt_evsT_widths σ (List.zip (tableHeightsOf rows) (List.zip bus.forms
      (tableWeights (tableHeightsOf rows) point pts.reverse))) _ hp
    refine ⟨hw, fun c x hcx hs ↦ ?_⟩
    obtain ⟨hrow, hht⟩ := vt_rows_getD (forms3 := bus.forms) hr (by rw [hforms]; exact hF7) point pts hi7
    have hiX : i < (vtRows (tableHeightsOf rows) bus.forms point pts).length := by omega
    have e : (vtRows (tableHeightsOf rows) bus.forms point pts)[i] =
        (vtRows (tableHeightsOf rows) bus.forms point pts).getD i default :=
      (List.getD_eq_getElem _ _ hiX).symm
    simp only [List.getElem_zip] at hs hcx ⊢
    rw [e] at hs hcx ⊢
    rw [hrow] at hs hcx
    rw [hht]
    have hop := vt_opcode_lt i hi7
    simp only [sent, hop, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨h5, hc⟩ := hs
    have h5' : i = 5 := h5
    subst h5'
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hcx
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hjx
    obtain ⟨rfl, rfl⟩ := hjx
    simp only [hevs, vtEvsT, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0, hc, ← vtKIdx_eq.2, ← vt_hidx5 σ, hidx]
  have A_flat : (List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs).flatMap sentOf =
      vtEvs σ := by
    refine vt_evsT_sent σ _ ?_
    simp only [vtRows]
    rw [List.map_fst_zip (by simp [vt_tableHeightsOf_length hr, hforms, hF7,
      LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, tables])]
  have hpts : (termsPure ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).take 11) ((powers (σ (.n (val% «verify_tables» "nxt[0]@3"))) 14).drop 11) pts.reverse
      (List.zip (vtRows (tableHeightsOf rows) bus.forms point pts) evs) 0 0 []).1 =
      σ (.n (val% «verify_tables» "claim")) := by
    rw [hforms]
    exact vt_asm_final hμ Lm hrd h bc hbc hz hmu hml hE hidxc hlm hr hτ hkb hwl16 hW hgn hτn hnm hpl
      hcprod hpeq hchi
  -- the table phase
  have hξ : (s0.grindSqueeze vtXiBits nc).1 = σ (.n (val% «verify_tables» "nxt[0]@3")) := hxi.symm
  have htot : bus.totals = [σ (.n (val% «verify_tables» "bus_table_total[0]")), σ (.n (val% «verify_tables» "bus_table_total[1]")),
      σ (.n (val% «verify_tables» "bus_table_total[2]"))] := by
    simp only [hbus, vtBus, hv3, List.getD_cons_zero, List.getD_cons_succ]
    rw [T0, T1, T2]
  have htarget : dot ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum +
      3)).drop (tables.map Table.nConstraints).sum) bus.totals = σ (.n (val% «verify_tables» "bus_target@3")) := by
    rw [vt_nConstraints, hξ, vt_powers_drop, htot, hT]
    simp only [dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil]
    ring
  have hn : L.tableLogHeights.foldl max 0 = n := vt_foldl_max hr hτn hτex
  have hsc : RunsTo (sumcheck (dot ((powers (s0.grindSqueeze vtXiBits nc).1
      ((tables.map Table.nConstraints).sum + 3)).drop (tables.map Table.nConstraints).sum)
      bus.totals) 4 (List.replicate n none)) (s0.grindSqueeze vtXiBits nc).2 xs (pts, claimN)
      ⟨SN, []⟩ := by
    rw [htarget, vt_fs_nil _ hpend5]; exact hrun
  have hfin' : (termsPure ((powers (s0.grindSqueeze vtXiBits nc).1
        ((tables.map Table.nConstraints).sum + 3)).take (tables.map Table.nConstraints).sum)
      ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum + 3)).drop
        (tables.map Table.nConstraints).sum) pts.reverse
      (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs) 0 0 []).1 = claimN := by
    rw [vt_nConstraints, hξ, ← h2648]
    exact hpts
  have A_flat' : (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs).flatMap sentOf =
      vtEvs σ := A_flat
  have hTP := vt_tablePhase_run L bus s0 nc hok hn hsc evs A_len A_w hfin'
  rw [A_flat', show (⟨SN, []⟩ : Fs).absorbAll (vtEvs σ) dsObserve = vtEvalFs SN σ from rfl] at hTP
  have hPI := vt_publicInputPhase_run L pi (vtEvalFs SN σ)
  set tclaims := (termsPure ((powers (s0.grindSqueeze vtXiBits nc).1
        ((tables.map Table.nConstraints).sum + 3)).take (tables.map Table.nConstraints).sum)
      ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum + 3)).drop
        (tables.map Table.nConstraints).sum) pts.reverse
      (List.zip (vtRows L.tableLogHeights bus.forms bus.point pts) evs) 0 0 []).2 with htc
  set pclaims := List.zipWith (fun column value ↦ (⟨column, (vtEvalFs SN σ).squeeze.1 ::
        List.replicate ((L.placement memory0).variableCount - 1) 0, value⟩ : ColumnClaim))
        [memory0, memory1] (([0, 1] : List (Fin 2)).map fun limb ↦
          multilinearEval [ofK ((digestHalves pi).1.limb limb),
            ofK ((digestHalves pi).2.limb limb)] [(vtEvalFs SN σ).squeeze.1]) with hpc
  have hAC := vt_asm_claims hμ Lm hrd h hbc hpi hz hmu hml hE hidxc hlm hr hτ hkb hgn hnm hτn hpl hchi
    h223 h224 bus rfl ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum
      + 3)).take (tables.map Table.nConstraints).sum)
      ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum + 3)).drop
        (tables.map Table.nConstraints).sum) bus.forms (by rw [hforms]; exact hF7)
  have hcl : bus.claims ++ tclaims ++ pclaims = vtAllClaims bc lm rows pi point pts
      ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum + 3)).take
        (tables.map Table.nConstraints).sum)
      ((powers (s0.grindSqueeze vtXiBits nc).1 ((tables.map Table.nConstraints).sum + 3)).drop
        (tables.map Table.nConstraints).sum) bus.forms σ := by
    rw [hpc, htc, ← hrm]
    rfl
  have hgw : grindWords vtXiBits nc = [nc] := by simp [grindWords, show vtXiBits ≠ 0 by decide]
  refine ⟨vtFreshWords σ ++ (ys ++ [σ (.n (val% «verify_tables» "x@8"))]) ++ ([nc] ++ (xs ++ vtEvs σ)),
    (vtEvalFs SN σ).squeeze.2.state, rows, bus, bus.claims ++ tclaims ++ pclaims, hr, ?rowsRead,
    ?dimsRead, ?h31, ?xsRead, ⟨slots, rfl, hbcp, rfl⟩, ?run, ?len, ?pool, ?cew, ?pipool, ?tctx,
    ?tok, ?cur⟩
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
    refine vt_readsAt_append (vt_readsAt_append hfr ?_) (vt_readsAt_append ?_ (vt_readsAt_append ?_ ?_))
    · rw [show (vtFreshWords σ).length = 7 from rfl]; exact hys
    · rw [show (vtFreshWords σ ++ (ys ++ [σ (.n (val% «verify_tables» "x@8"))])).length = 14 by simp [hysl, vtFreshWords]]
      intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      rw [loadHolds_mul_gen_pow, show (14 : ℕ) + 0 = 13 + 1 from rfl, ← loadHolds_mul_gen_pow,
        show σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 13 = σ (.n (val% «verify_tables» "cursor@4")) by rw [hcur4, mul_assoc, ← pow_add]]
      exact hnc
    · rw [show σ (.n (val% «verify_tables» "cursor@1")) * gen ^ (vtFreshWords σ ++ (ys ++ [σ (.n (val% «verify_tables» "x@8"))])).length * gen ^ [nc].length =
          σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2 by
        simp only [List.length_append, List.length_cons, List.length_nil, hysl,
          show (vtFreshWords σ).length = 7 from rfl, hcur4]
        ring]
      exact fun k hk ↦ by simpa using hxs k hk
    · intro k hk
      simp only [vtEvs, List.length_map, List.length_range] at hk
      simp only [vtEvs, List.getElem_map, List.getElem_range]
      rw [show σ (.n (val% «verify_tables» "cursor@1")) * gen ^ (vtFreshWords σ ++ (ys ++ [σ (.n (val% «verify_tables» "x@8"))])).length * gen ^ [nc].length *
          gen ^ xs.length = σ (.n (val% «verify_tables» "cursor@5")) by
        simp only [List.length_append, List.length_cons, List.length_nil, hysl, hxl,
          show (vtFreshWords σ).length = 7 from rfl, h2647, hcur4]
        ring]
      exact (vt_eval h.toF hk).1
  case run =>
    intro ev hev
    have hbv : BytecodeAt ev L.bytecode (point.take L.logBytecode ++ slots) (σ (.n (val% «verify_tables» "x@8"))) := by
      rw [← hbvr]; exact hev
    have hBR := vt_busRest_run ev L weights (σ (.n (val% «verify_tables» "beta"))) point values [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] rfl
      (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "x@8"))) slots
      ([σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")), σ (.n (val% «verify_tables» "x@7"))] ++ ys ++ [σ (.n (val% «verify_tables» "x@8"))]) ⟨S0, []⟩ s0 hsh hbv
    unfold tablesSeg
    exact RunsTo.of_eq (hBR.bind (hTP.bind (hPI.bind (runsTo_ret _ _)))) rfl
      (by simp [vtFreshWords, hgw]) (by simp only [hbus, htc, hpc, List.append_assoc]) rfl
  case len => rw [hcl]; exact hAC.1
  case pool => rw [hcl]; exact hAC.2.1
  case cew => rw [hcl, hcew]; exact hAC.2.2.1
  case pipool => rw [hcl]; exact hAC.2.2.2.1
  case tctx => rw [hcl, hgz, hrmr]; exact hAC.2.2.2.2
  case tok => exact hSF
  case cur =>
    rw [hcur', h2647, hcur4]
    simp only [List.length_append, vtEvs, List.length_map, List.length_range, hxl, hysl,
      show (vtFreshWords σ).length = 7 from rfl, List.length_cons, List.length_nil, pow_add]
    ring

end

end
end LeanVM.Guest.B1.Tables
