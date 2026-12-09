/-
  LeanVM.Guest.B1.Tables.Vt.AsmClaims

  `verify_tables`' column claims: the bus's five, the tables' `192` and the public input's two; of
  the `198` sent, the bus's and the public input's values are in `claim_pool`, the tables' at
  `col_eval_words`, and `TCtx` says what their columns and points are.
-/

module

import LeanVM.Guest.B1.Tables.Vt.AsmRun
public import LeanVM.Guest.B1.Tables.Vt.AsmForms
import LeanVM.Guest.B1.Tables.Vt.Pi
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.SelsAll
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
public import LeanVM.Guest.B1.Tables.Vt.SpecBus

/-!
# The column claims

`vtAllClaims`: the claims `tablesSeg` returns on the layout of the announced sizes, with the
evaluations `vtEvsT σ`. `vt_tab_claims`: the tables' sent claims, through `termsPure`, are
evaluation `k`'s claim on column `vtColOf k` at the point's first `h_t` coordinates, `KECCAK`'s
row index's dropped. `vt_asm_claims`: the sent claims are `N_CLAIMS`, their values are `claim_pool`'s
(bus, public input) and `col_eval_words`' (tables), and `TCtx` holds.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure termsPure_snd length_tableWeights)

@[expose] public section

/-- Evaluation `k`'s table. -/
def vtTabOf (k : ℕ) : ℕ :=
  if k < 13 then 0 else if k < 26 then 1 else if k < 33 then 2 else if k < 47 then 3
  else if k < 61 then 4 else 5

/-- Evaluation `k`'s column in its table: `KECCAK`'s skip the row index. -/
def vtLocOf (k : ℕ) : ℕ :=
  if vtTabOf k = vtKT ∧ vtKIdx ≤ k - vtB7.getD (vtTabOf k) 0 then k - vtB7.getD (vtTabOf k) 0 + 1
  else k - vtB7.getD (vtTabOf k) 0

/-- Evaluation `k`'s global column. -/
def vtColOf (k : ℕ) : ℕ := globalColumnBases.getD (vtTabOf k) 0 + vtLocOf k

/-- Evaluation `k`'s claim at the table sumcheck's point `chis`. -/
def vtClaimOf (rows : List ℕ) (chis : List E) (σ : Val) (k : ℕ) : ColumnClaim :=
  ⟨vtColOf k, chis.take (vtHt rows (vtTabOf k)), σ (.n (vtEvB k))⟩

/-- The tables' sent claims. -/
def vtTabClaims (rows : List ℕ) (chis : List E) (σ : Val) : List ColumnClaim :=
  (List.range 219).map (vtClaimOf rows chis σ)

/-- The public input's claims at `rm`. -/
def vtPubClaims (L : Layout) (pi : Digest256) (rm : E) : List ColumnClaim :=
  List.zipWith (fun column value ↦ ⟨column, rm ::
    List.replicate ((L.placement memory0).variableCount - 1) 0, value⟩)
    [memory0, memory1] (([0, 1] : List (Fin 2)).map fun limb ↦
      multilinearEval [ofK ((digestHalves pi).1.limb limb),
        ofK ((digestHalves pi).2.limb limb)] [rm])

/-- **All the claims** `tablesSeg` returns. -/
def vtAllClaims (bc : List K) (lm : ℕ) (rows : List ℕ) (pi : Digest256) (point pts cp fp : List E)
    (forms3 : List (List Form)) (σ : Val) : List ColumnClaim :=
  vtBusClaims (layoutOf bc lm rows) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3")))
      (σ (.n (val% «verify_tables» "x@4"))) ++
    (termsPure cp fp pts.reverse (List.zip (vtRows (tableHeightsOf rows) forms3 point pts)
      (vtEvsT σ)) 0 0 []).2 ++
    vtPubClaims (layoutOf bc lm rows) pi (σ (.n (val% «verify_tables» "nxt[0]@58")))

theorem vt_rows_length {rows : List ℕ} (hr : rows.length = 6) {forms3 : List (List Form)}
    (hf : forms3.length = 6) (e pts : List E) :
    (vtRows (tableHeightsOf rows) forms3 e pts).length = 6 := by
  simp [vtRows, vt_tableHeightsOf_length hr, hf, length_tableWeights, tables]

theorem vt_rows_getD {rows : List ℕ} (hr : rows.length = 6) {forms3 : List (List Form)}
    (hf : forms3.length = 6) (e pts : List E) {t : ℕ} (ht : t < 6) :
    ((vtRows (tableHeightsOf rows) forms3 e pts).getD t default).1 = tables.getD t default ∧
      ((vtRows (tableHeightsOf rows) forms3 e pts).getD t default).2.1 = vtHt rows t := by
  have hl := vt_rows_length hr hf e pts
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [vtRows, List.getElem_zip, vtHt]
  rw [List.getD_eq_getElem _ _ (by simp [tables]; omega),
    List.getD_eq_getElem _ _ (by rw [vt_tableHeightsOf_length hr]; omega)]
  exact ⟨rfl, rfl⟩

theorem vt_zipIdx_range {α : Type} (f : ℕ → E) (g : E × ℕ → α) (w : ℕ) :
    ((List.range w).map f).zipIdx.map g = (List.range w).map fun c ↦ g (f c, c) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem vt_tabOf_piece : ∀ t < 6, ∀ c < vtNE.getD t 0, vtTabOf (vtB7.getD t 0 + c) = t := by
  intro t ht c hc
  interval_cases t <;>
    simp only [vtB7, vtNE, vtTabOf, List.getD_cons_succ, List.getD_cons_zero] at hc ⊢ <;>
    split_ifs <;> omega

theorem vt_opcode_lt : ∀ t < 6, (tables.getD t default).opcode = t := by decide

/-- No table column but `KECCAK`'s row index is the row index's global column. -/
theorem vt_col_ne_idx : ∀ t < 6, ∀ c < vtWd.getD t 0, (t = vtKT → c ≠ vtKIdx) →
    globalColumnBases.getD t 0 + c ≠ keccakIdxColumn := by
  decide +kernel

theorem vt_keccak_ne_idx : (List.range 159).filter (fun c ↦ c ≠ vtKIdx) =
    (List.range 158).map fun c ↦ if c < vtKIdx then c else c + 1 := by
  decide +kernel

theorem vt_sentClaims_append (a b : List ColumnClaim) :
    sentClaims (a ++ b) = sentClaims a ++ sentClaims b := List.filter_append ..

/-- **A table's sent claims**: its evaluations read, at the table's height. -/
theorem vt_piece_claims (rows : List ℕ) (chis : List E) (σ : Val) {t : ℕ} (ht : t < 6) :
    sentClaims ((vtEvT σ t).zipIdx.map fun (value, column) ↦
        (⟨globalColumnBases.getD t 0 + column, chis.take (vtHt rows t), value⟩ : ColumnClaim)) =
      (List.range (vtNE.getD t 0)).map fun c ↦ vtClaimOf rows chis σ (vtB7.getD t 0 + c) := by
  rw [vtEvT, vt_zipIdx_range, sentClaims, List.filter_map]
  by_cases hk : t = 5
  · subst hk
    rw [List.filter_congr (q := fun c ↦ decide (c ≠ vtKIdx)) (fun c hc ↦ by
      have hc' := List.mem_range.mp hc
      by_cases h97 : c = vtKIdx
      · subst h97; simp [keccakIdxColumn, vtKIdx_eq.2, opKeccak]
      · simp only [Function.comp_apply, h97, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        exact vt_col_ne_idx 5 (by norm_num) c hc' (fun _ ↦ h97)),
      show vtWd.getD 5 0 = 159 from rfl, vt_keccak_ne_idx, List.map_map]
    refine List.map_congr_left fun c hc ↦ ?_
    have hc' := List.mem_range.mp hc
    have htab := vt_tabOf_piece 5 (by norm_num) c hc'
    simp only [vtB7, List.getD_cons_succ, List.getD_cons_zero] at htab
    have e1 : vtLocOf (61 + c) = if c < vtKIdx then c else c + 1 := by
      simp only [vtLocOf, htab, vtKT, vtKIdx, vtB7, List.getD_cons_succ, List.getD_cons_zero,
        true_and]
      split_ifs <;> omega
    have e2 : vtEvAt σ 5 (if c < vtKIdx then c else c + 1) = σ (.n (vtEvB (61 + c))) := by
      simp only [vtEvAt, vtKT, vtKIdx, vtB7, true_and, List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> first | omega | congr 3
    rw [show vtB7.getD 5 0 = 61 from rfl]
    simp only [Function.comp_apply, vtClaimOf, vtColOf, htab, e1, e2]
  · have hw : vtWd.getD t 0 = vtNE.getD t 0 := by interval_cases t <;> first | omega | rfl
    rw [List.filter_eq_self.2 (fun c hc ↦ by
      simpa using vt_col_ne_idx t ht c (List.mem_range.mp hc) (fun e ↦ absurd e hk)), hw]
    refine List.map_congr_left fun c hc ↦ ?_
    have hc' := List.mem_range.mp hc
    have htab := vt_tabOf_piece t ht c hc'
    simp only [vtClaimOf, vtColOf, vtLocOf, htab, vtEvAt, vtKT, hk, false_and, ↓reduceIte,
      Nat.add_sub_cancel_left]

/-- **The tables' sent claims.** -/
theorem vt_tab_claims {rows : List ℕ} (hr : rows.length = 6) {forms3 : List (List Form)}
    (hf : forms3.length = 6) (cp fp e pts : List E) (σ : Val) :
    sentClaims (termsPure cp fp pts.reverse (List.zip (vtRows (tableHeightsOf rows) forms3 e pts)
      (vtEvsT σ)) 0 0 []).2 = vtTabClaims rows pts.reverse σ := by
  rw [termsPure_snd, List.nil_append,
    vt_six _ (vt_rows_length hr hf e pts) default, vtEvsT,
    show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  have hR := fun t (ht : t < 6) ↦ vt_rows_getD hr hf e pts ht
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  obtain ⟨r0, s0⟩ := hR 0 (by norm_num)
  obtain ⟨r1, s1⟩ := hR 1 (by norm_num)
  obtain ⟨r2, s2⟩ := hR 2 (by norm_num)
  obtain ⟨r3, s3⟩ := hR 3 (by norm_num)
  obtain ⟨r4, s4⟩ := hR 4 (by norm_num)
  obtain ⟨r5, s5⟩ := hR 5 (by norm_num)
  rw [r0, s0, r1, s1, r2, s2, r3, s3, r4, s4, r5, s5, vt_opcode_lt 0 (by norm_num),
    vt_opcode_lt 1 (by norm_num), vt_opcode_lt 2 (by norm_num), vt_opcode_lt 3 (by norm_num),
    vt_opcode_lt 4 (by norm_num), vt_opcode_lt 5 (by norm_num)]
  simp only [vt_sentClaims_append]
  rw [vt_piece_claims rows _ σ (t := 0) (by norm_num), vt_piece_claims rows _ σ (t := 1) (by norm_num),
    vt_piece_claims rows _ σ (t := 2) (by norm_num), vt_piece_claims rows _ σ (t := 3) (by norm_num),
    vt_piece_claims rows _ σ (t := 4) (by norm_num), vt_piece_claims rows _ σ (t := 5) (by norm_num)]
  have hsplit : List.range 219 = List.range 13 ++ ((List.range 13).map (13 + ·) ++
      ((List.range 7).map (26 + ·) ++ ((List.range 14).map (33 + ·) ++
      ((List.range 14).map (47 + ·) ++ (List.range 158).map (61 + ·))))) := by
    rw [show 219 = 13 + (13 + (7 + (14 + (14 + 158)))) from rfl]
    simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
    simp only [← Nat.add_assoc, Nat.reduceAdd]
  rw [vtTabClaims, hsplit]
  simp only [List.map_append, List.map_map, Function.comp_def, vtNE, vtB7, List.getD_cons_succ,
    List.getD_cons_zero, Nat.zero_add]

theorem vt_claimColumns :
    [memory0, memory1, memoryFinalCounters, bytecodeFinalCounters] ++
      (List.range 219).map vtColOf ++ [memory0, memory1] = claimColumns := by
  decide +kernel

theorem vt_tabOf_lt (k : ℕ) : vtTabOf k < 6 := by
  unfold vtTabOf; split_ifs <;> omega

/-- The tables' claims' kappa sources: claim `4 + k` is table `vtTabOf k`'s height. -/
theorem vt_claimKappa_tab : ∀ k < 219, claimKappaSrc.getD (4 + k) 0 = vtTabOf k + 2 ∧
    claimKappaAdj (4 + k) = 0 := by decide +kernel

theorem vt_claimLowDim_tab (lm : ℕ) (τ : ℕ → ℕ) {k : ℕ} (hk : k < 219) :
    claimLowDim lm (vtTauList τ) (4 + k) = τ (vtTabOf k) := by
  obtain ⟨e1, e2⟩ := vt_claimKappa_tab k hk
  have := vt_tau_getD lm τ (vt_tabOf_lt k)
  simp only [List.cons_append, List.nil_append] at this
  rw [claimLowDim, e1, e2, Nat.add_zero, this]

/-- The bus's and the public input's claims are on other columns than the row index's. -/
theorem vt_fw_ne_idx : memory0 ≠ keccakIdxColumn ∧ memory1 ≠ keccakIdxColumn ∧
    memoryFinalCounters ≠ keccakIdxColumn ∧ bytecodeFinalCounters ≠ keccakIdxColumn := by
  decide +kernel

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **The claims.** -/
theorem vt_asm_claims {rd : Reader} (hrd : rd.read = Lm.read) {σ : Val} (h : VtH rd σ)
    {bc : List K} (hbc : bc.length = 2 ^ 23) {pi : Digest256}
    (hpi : (σ (.n (val% «verify_tables» "pi_0")), σ (.n (val% «verify_tables» "pi_1"))) = digestHalves pi) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hml : point.length < 33) (hE : ExpTablesAt rd (σ (.n (val% «verify_tables» "g_squares"))))
    (hidxc : ReadsAt rd (σ (.n (val% «verify_tables» "idxc_tab"))) idxcList) {lm : ℕ} (hlm : lm ≤ 32) {rows : List ℕ}
    (hr : rows.length = 6) (hτ : ∀ t < 6, vtHt rows t < 33)
    (hkb : ∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) =
      gen ^ ([0, lm] ++ vtTauList (vtHt rows)).getD i 0)
    {n : ℕ} (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hnm : n ≤ point.length)
    (hhn : ∀ t < 6, vtHt rows t ≤ n) {pts : List E} (hpl : pts.length = n)
    (hchi : ∀ i < n, LoadHolds rd (σ (.n (val% «verify_tables» "chi"))) (n - 1 - i) (pts.getD i 0))
    (h223 : LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 223 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0),
      ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]))
    (h224 : LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 224 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1),
      ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]))
    (bus : BusResult) (hbp : bus.point = point) (cp fp : List E) (forms3 : List (List Form))
    (hf : forms3.length = 6) :
    (sentClaims (vtAllClaims bc lm rows pi point pts cp fp forms3 σ)).length = nClaims ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "claim_pool")))
        (((sentClaims (vtAllClaims bc lm rows pi point pts cp fp forms3 σ)).take nBusClaims).map
          (·.value)) ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "cursor@5")))
        ((((sentClaims (vtAllClaims bc lm rows pi point pts cp fp forms3 σ)).drop
          nBusClaims).take nColEvals).map (·.value)) ∧
      ReadsAt rd (σ (.n (val% «verify_tables» "claim_pool")) * gen ^ nPooled)
        (((sentClaims (vtAllClaims bc lm rows pi point pts cp fp forms3 σ)).drop nPooled).map
          (·.value)) ∧
      TCtx rd (layoutOf bc lm rows) bus (sentClaims (vtAllClaims bc lm rows pi point pts cp fp
        forms3 σ)) [σ (.n (val% «verify_tables» "zeta")), σ (.n (val% «verify_tables» "chi")), σ (.n (val% «verify_tables» "nxt[0]@58")), σ (.n (val% «verify_tables» "g_bus_mu")), σ (.n (val% «verify_tables» "g_zc_n"))] := by
  obtain ⟨hl1, hl2, -⟩ := vt_sels hμ Lm hrd h hz hmu hml hE hidxc hlm hτ hkb
  have hk1 : σ (.n (val% «verify_tables» "kb[1]")) = gen ^ lm := by simpa using hkb 1 (by norm_num)
  have hk2 : σ (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19 := by
    have e0 : σ (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using hkb 0 (by norm_num)
    rw [vt_fw2_kappa h, e0, one_mul]
  obtain ⟨-, -, -, -, -, -, p0, p1, p2, p3⟩ := vt_fw h hz hl1 (by omega) hl2 hk1 hk2
  have hpi' : digestHalves pi = (σ (.n (val% «verify_tables» "pi_0")), σ (.n (val% «verify_tables» "pi_1"))) := hpi.symm
  obtain ⟨n0, n1, n2, n3⟩ := vt_fw_ne_idx
  -- the claims, explicitly
  have hB : vtBusClaims (layoutOf bc lm rows) point [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))]
      (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) =
      [⟨memory0, point.take lm, σ (.n (val% «verify_tables» "x@1"))⟩, ⟨memory1, point.take lm, σ (.n (val% «verify_tables» "x@2"))⟩,
        ⟨memoryFinalCounters, point.take lm, σ (.n (val% «verify_tables» "x@3"))⟩,
        ⟨bytecodeFinalCounters, point.take 19, σ (.n (val% «verify_tables» "x@4"))⟩] := by
    simp only [vtBusClaims, vt_layout_logMemory, vt_layout_logBytecode bc lm rows hbc]
    rfl
  have hP : vtPubClaims (layoutOf bc lm rows) pi (σ (.n (val% «verify_tables» "nxt[0]@58"))) =
      [⟨memory0, σ (.n (val% «verify_tables» "nxt[0]@58")) :: List.replicate (((layoutOf bc lm rows).placement memory0).variableCount - 1) 0,
          multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]⟩,
        ⟨memory1, σ (.n (val% «verify_tables» "nxt[0]@58")) :: List.replicate (((layoutOf bc lm rows).placement memory0).variableCount - 1) 0,
          multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]⟩] := by
    rw [vtPubClaims, hpi']
    simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left]
  have hT := vt_tab_claims hr hf cp fp point pts σ
  have hS : sentClaims (vtAllClaims bc lm rows pi point pts cp fp forms3 σ) =
      [⟨memory0, point.take lm, σ (.n (val% «verify_tables» "x@1"))⟩, ⟨memory1, point.take lm, σ (.n (val% «verify_tables» "x@2"))⟩,
        ⟨memoryFinalCounters, point.take lm, σ (.n (val% «verify_tables» "x@3"))⟩,
        ⟨bytecodeFinalCounters, point.take 19, σ (.n (val% «verify_tables» "x@4"))⟩] ++ vtTabClaims rows pts.reverse σ ++
      [⟨memory0, σ (.n (val% «verify_tables» "nxt[0]@58")) :: List.replicate (((layoutOf bc lm rows).placement memory0).variableCount - 1) 0,
          multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]⟩,
        ⟨memory1, σ (.n (val% «verify_tables» "nxt[0]@58")) :: List.replicate (((layoutOf bc lm rows).placement memory0).variableCount - 1) 0,
          multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]⟩] := by
    rw [vtAllClaims, hB, hP, vt_sentClaims_append, vt_sentClaims_append, hT]
    simp [sentClaims, n0, n1, n2, n3]
  rw [hS]
  have hNB : nBusClaims = 4 := rfl
  have hNC : nColEvals = 219 := rfl
  have hNP : nPooled = 223 := rfl
  have hTl : (vtTabClaims rows pts.reverse σ).length = 219 := by simp [vtTabClaims]
  refine ⟨by simp [vtTabClaims], ?_, ?_, ?_, ?_⟩
  · -- the bus's values in the pool
    rw [hNB, List.append_assoc, List.take_append_of_le_length (by simp)]
    intro k hk
    simp only [List.take_of_length_le (show [_, _, _, _].length ≤ 4 by simp),
      List.length_map, List.length_cons, List.length_nil] at hk
    simp only [List.take_of_length_le (show [_, _, _, _].length ≤ 4 by simp)]
    interval_cases k
    · simpa using p0
    · simpa using p1
    · simpa using p2
    · simpa using p3
  · -- the tables' evaluations, read in place
    rw [hNB, hNC, List.append_assoc, List.drop_append_of_le_length (by simp),
      List.drop_of_length_le (by simp), List.nil_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
    intro k hk
    simp only [List.length_map, hTl] at hk
    simp only [vtTabClaims, vtClaimOf, List.getElem_map, List.getElem_range]
    exact (vt_eval h.toF hk).1
  · -- the public input's values past the pool's `nPooled`
    rw [hNP, List.drop_left' (by simp [hTl])]
    intro k hk
    simp only [List.length_map, List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    · simpa using h223
    · simpa using h224
  · -- the context
    unfold TCtx
    have hchiR : ReadsAt rd (σ (.n (val% «verify_tables» "chi"))) pts.reverse := by
      intro k hk
      simp only [List.length_reverse, hpl] at hk
      have := hchi (n - 1 - k) (by omega)
      rw [show n - 1 - (n - 1 - k) = k by omega] at this
      rw [List.getElem_reverse]
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      convert this using 2
      omega
    have hTH : (layoutOf bc lm rows).tableLogHeights = vtTauList (vtHt rows) :=
      vt_tableHeights_eq hr
    refine ⟨pts.reverse, by rw [hbp]; exact hz, by rw [hbp]; exact hmu, hchiR,
      by rw [hgn, List.length_reverse, hpl], by rw [hbp, List.length_reverse, hpl]; exact hnm,
      by simp [vtTabClaims], ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, vtTabClaims, List.map_map,
        Function.comp_def, vtClaimOf]
      exact vt_claimColumns
    · intro j p hp
      rw [vt_layout_logMemory, hTH]
      simp only [List.map_append, List.map_cons, List.map_nil, vtTabClaims, List.map_map,
        Function.comp_def, vtClaimOf] at hp
      rcases Nat.lt_or_ge j 4 with hj | hj
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
          at hp
        have hlm' : (point.take lm).length = lm := by simp; omega
        have h19' : (point.take 19).length = 19 := by simp; omega
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun h5 ↦ absurd h5 (by omega), fun h5 ↦ absurd h5 (by omega)⟩
        · interval_cases j <;> simp at hp <;> subst hp
          · rw [hlm']; rfl
          · rw [hlm']; rfl
          · rw [hlm']; rfl
          · rw [h19']; rfl
        · interval_cases j <;> simp at hp <;> subst hp <;> rw [hbp] <;> simp
      rcases Nat.lt_or_ge j 223 with hj' | hj'
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
          at hp
        simp only [List.length_cons, List.length_nil, List.getElem?_map, List.getElem?_range
          (show j - 4 < 219 by omega), Option.map_some, Option.some.injEq] at hp
        subst hp
        have hk : j - 4 < 219 := by omega
        have hh := hhn _ (vt_tabOf_lt (j - 4))
        have hlen' : (pts.reverse.take (vtHt rows (vtTabOf (j - 4)))).length =
            vtHt rows (vtTabOf (j - 4)) := by simp; omega
        refine ⟨fun _ ↦ ?_, fun h5 ↦ absurd h5 (by omega), fun _ _ ↦ by simp, fun h5 ↦ absurd h5 (by omega)⟩
        rw [hlen', show j = 4 + (j - 4) by omega, vt_claimLowDim_tab lm (vtHt rows) hk,
          show 4 + (j - 4) - 4 = j - 4 by omega]
      · rw [List.getElem?_append_right (by simp; omega)] at hp
        have hj3 : j - (4 + 219) < 2 := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp; omega)] at hp
          exact absurd hp (by simp)
        refine ⟨fun h5 ↦ absurd h5 (by omega), fun h5 ↦ absurd h5 (by omega),
          fun _ h5 ↦ absurd h5 (by omega), fun _ ↦ ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range] at hp
        interval_cases h3 : j - (4 + 219) <;> simp at hp <;> exact hp.symm

end

end
end LeanVM.Guest.B1.Tables
