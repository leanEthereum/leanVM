/-
  LeanVM.Guest.B1.Tables.VtC.APSec

  `verify_tables`' statements before the bytecode's value on any memory holding what its prefix reads
  (`VtHonest.linP`), on an oracle agreeing with `vtWb` below `x@6`.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AObl
public import LeanVM.Guest.B1.Tables.VtC.BMain
public import LeanVM.Guest.B1.Tables.VtC.SLoads
import LeanVM.Guest.LitRef
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The prefix on what it reads

`VtHonest.ownW0 j`: own buffer `j`'s honest words (the records' pointers aside). `vt_linP_reads`,
`vt_linP_own`: a memory holding `linP` holds the caller's buffers and the own buffers but the records.
`vtP_secS`: statements `0 ..< block_index_mle` hold (`vtS_complete`) with its values; `vtP_hypA`: the bus
sides' hypotheses before the bytecode's value; `vtP_holds`: statements `0 ..< selector_sums[2]` hold
(`vtS_complete`, `vtB_completeA`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

/-! ## Facts of the data -/

theorem vtHt_eq {rows : List ℕ} (hr : rows.length = 6) {t : ℕ} (ht : t < 6) :
    vtHt rows t = max (log2Ceil (vtRw rows t)) (tableLogFloors.getD t 0) := by
  unfold vtHt vtRw tableHeightsOf
  rw [List.getD_eq_getElem _ _ (by simp [hr, tableLogFloors]; omega)]
  simp only [List.getElem_zipWith]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [tableLogFloors]; omega)]

set_option linter.unusedSimpArgs false

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- Own buffer `j`'s honest words, the records' pointers aside. -/
noncomputable def ownW0 (j : ℕ) : List E := (H.ownW B (fun _ ↦ 0)).getD j []

theorem ownW_length (tr : ℕ → E) : (H.ownW B tr).length = lit% vtNOwn := by
  have := congrArg List.length (H.ownW_lengths B tr)
  rw [List.length_map, H.sizes_length] at this
  exact this

theorem ownW0_head {j : ℕ} (hj : j < 4) : H.ownW0 B j =
    [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD j [] := by
  unfold ownW0 VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]

theorem ownW0_sh {t : ℕ} (ht : t < 6) : H.ownW0 B (4 + 2 * t) = vtShEqW H.point H.τ t ∧
    H.ownW0 B (5 + 2 * t) = vtShGW H.point H.τ t := by
  have e : ∀ k < 12, H.ownW0 B (4 + k) = H.shW.getD k [] := by
    intro k hk
    unfold ownW0 VtHonest.ownW
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]
    simp
  rw [show 5 + 2 * t = 4 + (2 * t + 1) by omega, e _ (by omega), e _ (by omega)]
  simp only [VtHonest.shW]
  interval_cases t <;> exact ⟨rfl, rfl⟩

theorem ownW0_mid {k : ℕ} (hk : k < 2) : H.ownW0 B (16 + k) =
    [H.point.map (1 + ·), vtIdxBufW H.point H.lm].getD k [] := by
  unfold ownW0 VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]
  simp [VtHonest.shW_length, show 16 + k - 4 - 12 = k by omega]

theorem ownW0_F {b : ℕ} (hb : b < 4) : H.ownW0 B (18 + b) = offBits (H.offP.getD b 0) := by
  unfold ownW0 VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show 18 + b - 4 - 12 - 2 = b by omega, hb]

theorem ownW0_P {i : ℕ} (hi : i < lit% nTableBlocks) : H.ownW0 B (22 + i) =
    offDigits (H.offP.getD (4 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1) := by
  unfold ownW0 VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show 22 + i - 4 - 12 - 2 - 4 = i by omega, hi]

theorem ownW0_C {i : ℕ} (hi : i < lit% nCountBlocks) : H.ownW0 B (lit% vtOwnC + i) =
    offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1) := by
  unfold ownW0 VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega),
    List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega), List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show lit% vtOwnC + i - 4 - 12 - 2 - 4 - lit% nTableBlocks = i by omega, hi]

end VtHonest

/-! ## What a memory holding `linP` holds -/

section
variable {H : VtHonest} {B : VtBases} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ} {rd : Reader}

theorem vt_linP_lin (hm : MemL rd (H.linP B fs S₀ fp)) {q : ℕ × List E} (hq : q ∈ H.linLAt B S₀) :
    ReadsAt rd (ptr q.1) q.2 :=
  hm q (List.mem_append_left _ hq)

/-- Own buffer `j` (not the records) in `linP`. -/
theorem vt_linP_ownMem {j : ℕ} (hj : j < lit% vtNOwn) (h125 : j ≠ lit% vtOwnZ) :
    (H.ownJ fs fp j, H.ownW0 B j) ∈ H.linP B fs S₀ fp := by
  have hb : (H.ownAt fs fp).length = lit% vtNOwn := H.ownAt_length fs fp
  have ho := H.ownW_length B (fun _ ↦ 0)
  refine List.mem_append_right _ (List.mem_eraseIdx_iff_getElem?.mpr ⟨j, h125, ?_⟩)
  rw [bufL, List.getElem?_zip_eq_some]
  refine ⟨?_, ?_⟩
  · rw [show bases (fp + fs fn_idx% «verify_tables») H.sizes = H.ownAt fs fp from rfl, VtHonest.ownJ,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [VtHonest.ownW0, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem vt_linP_own (hm : MemL rd (H.linP B fs S₀ fp)) {j : ℕ} (hj : j < lit% vtNOwn) (h125 : j ≠ lit% vtOwnZ) :
    ReadsAt rd (ptr (H.ownJ fs fp j)) (H.ownW0 B j) :=
  hm _ (vt_linP_ownMem hj h125)

theorem vt_linL_mem {q : ℕ × List E} (hq : q ∈ (H.linL B).tail) : q ∈ H.linLAt B S₀ :=
  List.mem_cons_of_mem _ hq

end

/-! ## The prefix's statements -/

section
variable (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (S₀ : KeccakState) (fp : ℕ)
variable {rd : Reader} {w : ℕ → E} {κ : ℕ}

local notation "σv" => vtσ rd w (H.args B)

theorem vtAllocVars_lt : ∀ j < lit% vtOwnZ, vtAllocVars.getD j 0 < (val% «verify_tables» "x@6") := by decide +kernel

theorem vtSelK_lt : (∀ i < lit% nTableBlocks, vtSelKP i + 1 < (val% «verify_tables» "x@6")) ∧ ∀ i < lit% nCountBlocks, vtSelKC i + 1 < (val% «verify_tables» "x@6") := by decide +kernel

theorem vtAllocVars_at :
    (∀ j < 4, vtAllocVars.getD j 0 = (val% «verify_tables» "group_key") + j) ∧
    (∀ t < 6, vtAllocVars.getD (4 + 2 * t) 0 = vtShV t + 11 ∧ vtAllocVars.getD (5 + 2 * t) 0 = vtShV t + 15) ∧
    vtAllocVars.getD 16 0 = val% «verify_tables» "zeta1" ∧
    vtAllocVars.getD 17 0 = val% «verify_tables» "block_index_mle" ∧
    (∀ b < 4, vtAllocVars.getD (18 + b) 0 = vtFwW b + 6) ∧
    (∀ i < lit% nTableBlocks, vtAllocVars.getD (22 + i) 0 = (vtPushSel.getD i default).2.2.1) ∧
    (∀ i < lit% nCountBlocks, vtAllocVars.getD (lit% vtOwnC + i) 0 = (vtCountSel.getD i default).2.2.1) := by
  decide +kernel

/-- An own buffer below the records, through the oracle. -/
theorem vt_ownRead (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i)
    {j v : ℕ} (hj : j < lit% vtOwnZ) (hv : vtAllocVars.getD j 0 = v) : ReadsAt rd (w v) (H.ownW0 B j) := by
  rw [← hv, hw _ (vtAllocVars_lt j hj), vtWb_alloc H cert fs fp (by omega)]
  exact vt_linP_own hm (by omega) (by omega)

set_option maxRecDepth 20000 in
/-- **Statements `0 ..< 743`** on a memory holding `linP`, with the values the bus sides read. -/
theorem vtP_secS (hκ : 14 ≤ κ) (hs : VtShape H) (hlow : LowDef κ rd) (hm : MemL rd (H.linP B fs S₀ fp))
    (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    (∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "block_index_mle"), VSH (coreProgram.Rel rd) rd σv s) ∧
      (∀ i < 8, σv (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, H.lm] ++ vtTauList H.τ).getD i 0) ∧
      (∀ x < lit% nSideBlocks, σv (.n (vtBoffV x)) = gen ^ (stackOffsets (vtSizesP H.lm H.τ)).1.getD x 0) ∧
      (∀ x < lit% nCountBlocks, σv (.n (vtBoffV (lit% countBlock0 + x))) = gen ^ (stackOffsets (vtSizesC H.τ)).1.getD x 0) ∧
      (∀ t < 6, σv (.n (vtShLen t)) = gen ^ (H.point.length - H.τ t)) ∧
      σv (.n (val% «verify_tables» "zeta1")) = w (val% «verify_tables» "zeta1") ∧
      (∀ t < 6, σv (.n (vtEqV t)) = w (vtShV t + 11) ∧ σv (.n (vtGV t)) = w (vtShV t + 15)) ∧
      (∀ t < 6, σv (.n (vtPadV t)) = paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t)) ∧
      (∀ i < 4, σv (.n ((val% «verify_tables» "group_key") + i)) = w ((val% «verify_tables» "group_key") + i)) ∧
      (∀ t < 6, σv (.n (vtShV t + 10)) = gen ^ (8 * (H.point.length - H.τ t + 1)) ∧
        σv (.n (vtShV t + 14)) = gen ^ (4 * (H.point.length - H.τ t + 1))) := by
  obtain ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hfitP, hfitC, hbc⟩ := hs
  have hl : (H.args B).length = 16 := rfl
  have p : ∀ i < 16, σv (.n i) = (H.args B).getD i 0 := fun i hi ↦ vt_param hl hi
  have lin : ∀ q ∈ (H.linL B).tail, ReadsAt rd (ptr q.1) q.2 := fun q hq ↦ vt_linP_lin hm (vt_linL_mem hq)
  have mZeta : ReadsAt rd (ptr B.zeta) H.point := lin (B.zeta, H.point) (by simp [VtHonest.linL])
  have mDims : ReadsAt rd (ptr B.dims) H.dimsW := lin (B.dims, H.dimsW) (by simp [VtHonest.linL])
  have mRows : ReadsAt rd (ptr B.rows) (H.rows.map eOfNat) := lin (B.rows, H.rows.map eOfNat) (by simp [VtHonest.linL])
  have mSq : ReadsAt rd (ptr B.sq) expTableWordsW := lin (B.sq, expTableWordsW) (by simp [VtHonest.linL])
  obtain ⟨a03, aSh, a16, -, -, -, -⟩ := vtAllocVars_at
  have own := fun {j v : ℕ} (hj : j < lit% vtOwnZ) (hv : vtAllocVars.getD j 0 = v) ↦
    vt_ownRead H B cert fs S₀ fp (rd := rd) hm hw hj hv
  have o0 : ReadsAt rd (w (val% «verify_tables» "group_key")) (vtGKeyW H.lm H.τ) := by
    simpa [VtHonest.ownW0_head H B (j := 0) (by norm_num)] using own (j := 0) (by norm_num) (a03 0 (by norm_num))
  have o1 : ReadsAt rd (w (val% «verify_tables» "group_size")) (vtGSizeW H.lm H.τ) := by
    simpa [VtHonest.ownW0_head H B (j := 1) (by norm_num)] using own (j := 1) (by norm_num) (a03 1 (by norm_num))
  have o2 : ReadsAt rd (w (val% «verify_tables» "group_base")) (vtGBaseW H.lm H.τ) := by
    simpa [VtHonest.ownW0_head H B (j := 2) (by norm_num)] using own (j := 2) (by norm_num) (a03 2 (by norm_num))
  have o3 : ReadsAt rd (w (val% «verify_tables» "group_order")) (vtGOrdW H.lm H.τ) := by
    simpa [VtHonest.ownW0_head H B (j := 3) (by norm_num)] using own (j := 3) (by norm_num) (a03 3 (by norm_num))
  have oZ1 : ReadsAt rd (w (val% «verify_tables» "zeta1")) (H.point.map (1 + ·)) := by
    simpa [VtHonest.ownW0_mid H B (k := 0) (by norm_num)] using own (j := 16) (by norm_num) a16
  have oSh : ∀ t < 6, ReadsAt rd (w (vtShV t + 11)) (vtShEqW H.point H.τ t) ∧
      ReadsAt rd (w (vtShV t + 15)) (vtShGW H.point H.τ t) := fun t ht ↦
    ⟨(VtHonest.ownW0_sh H B ht).1 ▸ own (j := 4 + 2 * t) (by omega) (aSh t ht).1,
      (VtHonest.ownW0_sh H B ht).2 ▸ own (j := 5 + 2 * t) (by omega) (aSh t ht).2⟩
  have hrows : ∀ t < 6, LoadHolds rd (σv (.n (val% «verify_tables» "table_rows"))) t (eOfNat (vtRw H.rows t)) := by
    intro t ht
    have e : (H.args B).getD 7 0 = ptr B.rows := rfl
    rw [p 7 (by norm_num), e]
    have := mRows t (by simp [hr]; omega)
    rw [List.getElem_map] at this
    rw [vtRw, List.getD_eq_getElem _ _ (by omega)]
    exact this
  have hrun : ∀ t < 6, RunTables rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) ((H.point.map (1 + ·)).drop (H.τ t))
      ((gSquaresList.drop (H.τ t)).take (H.point.length - H.τ t)) :=
    fun t ht ↦ vt_runTables hμ33 (oSh t ht).1 (oSh t ht).2
  have hpad : ∀ t < 6, RunPads rd (w (vtShV t + 11)) (w (vtShV t + 15))
      (H.point.length - H.τ t) (H.point.drop (H.τ t)) :=
    fun t ht ↦ vt_runPads hμ33 (oSh t ht).1 (oSh t ht).2
  have wPad : ∀ t < 6, w (vtPadV t) = paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t) ∧
      w (vtPadV t + 1) = PadLead (H.τ t) (vtRw H.rows t) ∧ w (vtPadV t + 2) = PadRest (H.τ t) (vtRw H.rows t) := by
    intro t ht
    have h1 : vtPadV t + 2 < (val% «verify_tables» "x@6") := by interval_cases t <;> decide
    obtain ⟨e0, e1, e2⟩ := vtWb_pad H cert fs fp ht
    exact ⟨(hw _ (by omega)).trans e0, (hw _ (by omega)).trans e1, (hw _ h1).trans e2⟩
  have w768 : w (val% «verify_tables» "zeta1_done") = 0 :=
    (hw _ (by decide)).trans (vtWb_misc H cert fs fp).1
  obtain ⟨sV, skb, sGrp, sP, sC, sPad, sSh, s699, sSz, sSp⟩ :=
    vtS_complete (rd := rd) (w := w) (args := H.args B) hl (hlow.mono hκ) hlm H.point hμ33 H.τ (vtRw H.rows)
      (fun t ht ↦ vtHt_eq hr ht) hτ31 hτμ (by rw [p 4 (by norm_num)]; exact mZeta)
      (p 5 (by norm_num)) (by rw [p 6 (by norm_num)]; exact mDims) hrows
      (by rw [p 8 (by norm_num)]; exact vt_expTablesAt mSq) o0 o1 o2 o3 oZ1 hrun hpad wPad w768
  rw [vt_sizesP_eq] at sP
  rw [vt_sizesC_eq] at sC
  exact ⟨sV, skb, sP, sC, sSh, s699, sSp, sPad, sGrp, sSz⟩

set_option maxRecDepth 20000 in
/-- **The bus sides' hypotheses before the bytecode's value** on a memory holding `linP`. -/
theorem vtP_hypA (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    VtBHypA rd w (H.args B) ⟨H.point, H.lm, H.rows, H.weights, H.xs5, H.bv, H.values, H.bc, H.pi⟩ := by
  obtain ⟨sV, skb, sP, sC, sSh, s699, sSp, -⟩ := vtP_secS H B cert fs S₀ fp hκ hs hlow hm hw
  obtain ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hfitP, hfitC, hbc⟩ := hs
  have hl : (H.args B).length = 16 := rfl
  have lin : ∀ q ∈ (H.linL B).tail, ReadsAt rd (ptr q.1) q.2 := fun q hq ↦ vt_linP_lin hm (vt_linL_mem hq)
  obtain ⟨-, aSh, a16, a17, aF, aP, aC⟩ := vtAllocVars_at
  have own := fun {j v : ℕ} (hj : j < lit% vtOwnZ) (hv : vtAllocVars.getD j 0 = v) ↦
    vt_ownRead H B cert fs S₀ fp (rd := rd) hm hw hj hv
  have hx5 := h.hx5
  have mCur : ReadsAt rd (ptr B.cur) H.curW := lin (B.cur, H.curW) (by simp [VtHonest.linL])
  have mFs : ReadsAt rd ((H.args B).getD 0 0) (cellsList S₀) :=
    vt_linP_lin hm (q := (B.fsE, cellsList S₀)) (by simp [VtHonest.linLAt])
  have mPool : ReadsAt rd (ptr B.pool) H.poolW := lin (B.pool, H.poolW) (by simp [VtHonest.linL])
  have mIdxc : ReadsAt rd (ptr B.idxc) vtIdxcW := lin (B.idxc, vtIdxcW) (by simp [VtHonest.linL])
  have mZeta : ReadsAt rd (ptr B.zeta) H.point := lin (B.zeta, H.point) (by simp [VtHonest.linL])
  have hcur : ReadsAt rd ((H.args B).getD 1 0) (H.xs5 ++ [H.bv]) := by
    have m : ReadsAt rd (ptr B.cur) (H.xs5 ++ [H.bv] ++ H.xsR ++ H.sentW) := mCur
    exact (readsAt_append.mp (readsAt_append.mp m).1).1
  have hpool : ∀ i < 5, LoadHolds rd ((H.args B).getD 11 0) i (H.xs5.getD i 0) := by
    intro i hi
    have m : ReadsAt rd (ptr B.pool) (H.xs5 ++ List.replicate nColEvals 0) := mPool
    have m4 := (readsAt_append.mp m).1
    show LoadHolds rd (ptr B.pool) i _
    rw [List.getD_eq_getElem H.xs5 0 (by omega)]
    exact m4 i (by omega)
  have hwB := fun {i : ℕ} (hi : i < (val% «verify_tables» "x@6")) ↦ hw i hi
  exact
    { hl := hl, hlow := hlow.mono hκ, hml := hμ33, hlmμ := hlmμ, h19 := h19, h1p := le_trans (by norm_num) h19, hpi := rfl, hr := hr, hτμ := hτμ,
      hmu := rfl, hz := mZeta, hxl := hx5, hcur := hcur, hpool := hpool, hidxc := mIdxc,
      hcap := ⟨S₀, ptrAt_of_reads mFs⟩,
      ekb := skb, eoP := sP, eoC := sC, eSh := sSh, e699 := s699, eSp := sSp,
      hz1 := by simpa [VtHonest.ownW0_mid H B (k := 0) (by norm_num)] using own (j := 16) (by norm_num) a16,
      hrun := fun t ht ↦ by
        have e := VtHonest.ownW0_sh H B ht
        exact vt_runTables hμ33 (e.1 ▸ own (j := 4 + 2 * t) (by omega) (aSh t ht).1)
          (e.2 ▸ own (j := 5 + 2 * t) (by omega) (aSh t ht).2),
      hidxB := by simpa [VtHonest.ownW0_mid H B (k := 1) (by norm_num)] using own (j := 17) (by norm_num) a17,
      hfitP := hfitP, hfitC := hfitC,
      hbitsF := fun b hb ↦ (VtHonest.ownW0_F H B hb) ▸ own (j := 18 + b) (by omega) (aF b hb),
      hdigP := fun i hi ↦ (VtHonest.ownW0_P H B hi) ▸ own (j := 22 + i) (by omega) (aP i hi),
      hdigC := fun i hi ↦ (VtHonest.ownW0_C H B hi) ▸ own (j := lit% vtOwnC + i) (by omega) (aC i hi),
      hwF := fun b hb ↦ by
        have h1 : vtFwW b + 11 < (val% «verify_tables» "x@6") := by interval_cases b <;> decide
        exact ⟨(hwB (by omega)).trans (vtWb_fw H cert fs fp hb).1, (hwB h1).trans (vtWb_fw H cert fs fp hb).2⟩,
      hwP := fun i hi ↦ ⟨(hwB (by have := vtSelK_lt.1 i hi; simp only [vtSelKP] at this; omega)).trans (vtWb_push H cert fs fp hi).1,
        (hwB (vtSelK_lt.1 i hi)).trans (vtWb_push H cert fs fp hi).2⟩,
      hwC := fun i hi ↦ ⟨(hwB (by have := vtSelK_lt.2 i hi; simp only [vtSelKC] at this; omega)).trans (vtWb_count H cert fs fp hi).1,
        (hwB (vtSelK_lt.2 i hi)).trans (vtWb_count H cert fs fp hi).2⟩,
      hwI := ⟨(hwB (by decide)).trans (vtWb_misc H cert fs fp).2.2.1,
        (hwB (by decide)).trans (vtWb_misc H cert fs fp).2.2.2.1,
        (hwB (by decide)).trans (vtWb_misc H cert fs fp).2.2.2.2⟩ }

set_option maxRecDepth 20000 in
/-- **Statements `0 ..< selector_sums[2]`** on a memory holding `linP`. -/
theorem vtP_holds (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    ∀ s ∈ vtPre.take (pos% «verify_tables» "selector_sums[2]"), VSH (coreProgram.Rel rd) rd σv s := by
  obtain ⟨sV, -⟩ := vtP_secS H B cert fs S₀ fp hκ hs hlow hm hw
  have hB := vtB_completeA (vtP_hypA H B cert fs S₀ fp hκ h hs hlow hm hw)
  have hall := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "block_index_mle")
    (l2 := span% «verify_tables» "block_index_mle" "selector_sums[2]") sV (by simpa using hB)
  simpa using hall

end

end
end LeanVM.Guest.B1.Tables
