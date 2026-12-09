/-
  LeanVM.Guest.B1.Tables.VtC.ADefs

  `verify_tables`' honest memory and oracle: the caller's buffers, its own buffers in allocation
  order at the bump allocator's positions, and the oracle's words.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Tables.VtC.BAll
public import LeanVM.Guest.B1.Tables.VtC.SAll
public import LeanVM.Guest.B1.Selectors.LayoutBasic
public import LeanVM.Guest.B1.Bits.GrindFwd
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables

/-!
# Strided buffers

`getD_flatMap_const`: a flattening of blocks of `S` words holds block `i` at `S·i`.

`vtShEqW`, `vtShGW`: table `t`'s shared selector tables' buffers (`shared_eq[t]`, `shared_g[t]`):
nibble `j`'s eq levels (stride `32`) and `g`-power table (stride `16`) of the run of `|point| − τ_t`
coordinates above `τ_t`. `vt_runTables`, `vt_runPads`: they give `RunTables`, `RunPads`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The shared selector tables -/

/-- Table `t`'s `shared_eq` words: nibble `j`'s eq levels at `32 j`, zeros past them, `8(n + 1)` words for
its run of `n = |point| - τ_t` coordinates. -/
def vtShEqW (point : List E) (τ : ℕ → ℕ) (t : ℕ) : List E :=
  (List.range (8 * (point.length - τ t + 1))).map fun k ↦
    if k / 32 < (point.length - τ t + 3) / 4 then
      (eqLevels (nib (point.drop (τ t)) (k / 32)) (nib ((point.map (1 + ·)).drop (τ t)) (k / 32))).getD
        (k % 32) 0
    else 0

/-- Table `t`'s `shared_g` words: nibble `j`'s `g`-power table at `16 j`, zeros past them, `4(n + 1)`
words. -/
def vtShGW (point : List E) (τ : ℕ → ℕ) (t : ℕ) : List E :=
  (List.range (4 * (point.length - τ t + 1))).map fun k ↦
    if k / 16 < (point.length - τ t + 3) / 4 then
      (gTable (nib ((gSquaresList.drop (τ t)).take (point.length - τ t)) (k / 16))).getD (k % 16) 0
    else 0

theorem vtShEqW_length (point : List E) (τ : ℕ → ℕ) (t : ℕ) :
    (vtShEqW point τ t).length = 8 * (point.length - τ t + 1) := by
  simp [vtShEqW]

theorem vtShGW_length (point : List E) (τ : ℕ → ℕ) (t : ℕ) :
    (vtShGW point τ t).length = 4 * (point.length - τ t + 1) := by
  simp [vtShGW]

/-- A nibble of a run of `n` words: at most `4` wide, inside the run. -/
theorem nib_width {l : List E} {n j : ℕ} (hl : l.length = n) (hj : j < (n + 3) / 4) :
    (nib l j).length ≤ 4 ∧ 4 * j + (nib l j).length ≤ n ∧ 0 < (nib l j).length := by
  simp only [nib, List.length_take, List.length_drop, hl]; omega

theorem two_pow_succ_sub_two_le {w : ℕ} (hw : w ≤ 4) :
    2 ^ (w + 1) - 2 ≤ 8 * w ∧ 2 ^ w ≤ 4 * w + 1 ∧ 2 ^ w ≤ 16 ∧ 2 ^ (w + 1) - 2 ≤ 30 := by
  interval_cases w <;> simp

/-- **Table `t`'s buffers give `RunTables`.** -/
theorem vt_runTables {rd : Reader} {pe pg : E} {point : List E} {τ : ℕ → ℕ} {t : ℕ}
    (hμ : point.length < 33) (he : ReadsAt rd pe (vtShEqW point τ t))
    (hg : ReadsAt rd pg (vtShGW point τ t)) :
    RunTables rd pe pg (point.length - τ t) (point.drop (τ t)) ((point.map (1 + ·)).drop (τ t))
      ((gSquaresList.drop (τ t)).take (point.length - τ t)) := by
  intro j hj
  have hsql : gSquaresList.length = 34 := by simp [gSquaresList]
  obtain ⟨hw4, hwn, -⟩ := nib_width (l := point.drop (τ t)) (by simp) hj
  have hw1 : (nib ((point.map (1 + ·)).drop (τ t)) j).length = (nib (point.drop (τ t)) j).length := by
    simp [nib]
  have hgw : (nib ((gSquaresList.drop (τ t)).take (point.length - τ t)) j).length =
      (nib (point.drop (τ t)) j).length := by
    simp [nib, hsql]; omega
  obtain ⟨b1, b2, b3, b4⟩ := two_pow_succ_sub_two_le hw4
  constructor
  · rw [tbReadsAt_gen_pow_mul]
    intro k hk
    rw [eqLevels_length rfl hw1] at hk
    have hlt : 32 * j + k < (vtShEqW point τ t).length := by rw [vtShEqW_length]; omega
    have := he (32 * j + k) hlt
    simp only [vtShEqW, List.getElem_map, List.getElem_range] at this
    rwa [show (32 * j + k) / 32 = j by omega, show (32 * j + k) % 32 = k by omega, ite_pos' hj,
      List.getD_eq_getElem _ _ (by rw [eqLevels_length rfl hw1]; exact hk)] at this
  · rw [tbReadsAt_gen_pow_mul]
    intro k hk
    rw [gTable_length rfl, hgw] at hk
    have hk16 : k < 16 := by omega
    have hlt : 16 * j + k < (vtShGW point τ t).length := by rw [vtShGW_length]; omega
    have := hg (16 * j + k) hlt
    simp only [vtShGW, List.getElem_map, List.getElem_range] at this
    rwa [show (16 * j + k) / 16 = j by omega, show (16 * j + k) % 16 = k by omega, ite_pos' hj,
      List.getD_eq_getElem _ _ (by rw [gTable_length rfl, hgw]; exact hk)] at this

/-- **Table `t`'s buffers give `RunPads`**: past each nibble's tables, zeros. -/
theorem vt_runPads {rd : Reader} {pe pg : E} {point : List E} {τ : ℕ → ℕ} {t : ℕ}
    (hμ : point.length < 33) (he : ReadsAt rd pe (vtShEqW point τ t))
    (hg : ReadsAt rd pg (vtShGW point τ t)) :
    RunPads rd pe pg (point.length - τ t) (point.drop (τ t)) := by
  intro j hj
  have hsql : gSquaresList.length = 34 := by simp [gSquaresList]
  obtain ⟨hw4, hwn, -⟩ := nib_width (l := point.drop (τ t)) (by simp) hj
  have hw1 : (nib ((point.map (1 + ·)).drop (τ t)) j).length = (nib (point.drop (τ t)) j).length := by
    simp [nib]
  have hgw : (nib ((gSquaresList.drop (τ t)).take (point.length - τ t)) j).length =
      (nib (point.drop (τ t)) j).length := by
    simp [nib, hsql]; omega
  constructor
  · intro e he1 he2
    rw [loadHolds_mul_gen_pow]
    have hlt : 32 * j + e < (vtShEqW point τ t).length := by rw [vtShEqW_length]; omega
    have := he (32 * j + e) hlt
    simp only [vtShEqW, List.getElem_map, List.getElem_range] at this
    rwa [show (32 * j + e) / 32 = j by omega, show (32 * j + e) % 32 = e by omega, ite_pos' hj,
      List.getD_eq_default _ _ (by rw [eqLevels_length rfl hw1]; exact he1)]
      at this
  · intro u hu1 hu2
    rw [loadHolds_mul_gen_pow]
    have hlt : 16 * j + u < (vtShGW point τ t).length := by rw [vtShGW_length]; omega
    have := hg (16 * j + u) hlt
    simp only [vtShGW, List.getElem_map, List.getElem_range] at this
    rwa [show (16 * j + u) / 16 = j by omega, show (16 * j + u) % 16 = u by omega, ite_pos' hj,
      List.getD_eq_default _ _ (by rw [gTable_length rfl, hgw]; exact hu1)] at this

end
end LeanVM.Guest.B1.Tables

/-!
# The honest memory

`VtBases`: the caller's buffers' addresses (the cursor, `zeta`, `dims_g`, `table_rows`,
`g_squares` (the exponent table), `fp_w`, `claim_pool`, `chi`, `gkr_leaves`, `bc_point`; `tabs` is `g_squares`' window section)
and the first word of `verify_tables`' own buffers. `VtHonest.args`: the 20 arguments. `VtHonest.linL`: the caller's
buffers' honest words. `vtAllocVars`: the 122 allocations' values, in order (`vt_allocs`, by the
kernel); `VtHonest.sizes`, `VtHonest.ownW`: their sizes and honest words; `VtHonest.ownL`: them
at the bump allocator's positions. `VtWOk`: what the oracle answers (the allocations' pointers,
the witnesses, the callees' returns).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure blockSel)

@[expose] public section

/-- The exponent table's words and its bit windows (`exponent_tables`). -/
def expTableWordsW : List E := expTableWords ++ (List.range (2 ^ winTabBits)).map eOfNat

theorem length_expTableWordsW : expTableWordsW.length = 236 + 2 ^ winTabBits := by
  simp [expTableWordsW, expTableWords, length_etWordsN]

/-- **The exponent table holds what `verify_tables` reads of it.** -/
theorem vt_expTablesAt {rd : Reader} {sq : E} (h : ReadsAt rd sq expTableWordsW) :
    ExpTablesAt rd sq := by
  have hl : expTableWords.length = 236 := by simp [expTableWords, length_etWordsN]
  have hE : ExpTables rd sq := (expTables_iff_words _ _).2 fun o ho ↦ by
    have := h o (by rw [length_expTableWordsW]; exact Nat.lt_add_right _ ho)
    rw [← List.getD_eq_getElem _ 0, expTableWordsW, List.getD_append _ _ _ _ (by omega)] at this
    exact this
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun gi hgi ↦ ?_, fun n hn ↦ ?_⟩
  · simp only [gSquaresList, List.length_map, List.length_range] at hk
    simpa [gSquaresList] using hE.1 k hk
  · simp only [rankKeysList, List.length_map, List.length_range] at hk
    rw [loadHolds_mul_gen_pow]
    simpa [rankKeysList] using hE.2.2.1 k hk
  · simp only [sideTabList, List.length_map, List.length_range] at hgi
    rw [loadHolds_mul_gen_pow]
    simp only [sideTabList, List.getElem_map, List.getElem_range]
    have h0 := fun gi (h1 : gi < 9) ↦ hE.2.2.2 0 (by decide) gi (by simp [B1.sideGroupStart]) (by
      simpa [B1.sideGroupStart] using h1)
    have h1 := fun gi (h1 : 9 ≤ gi) (h2 : gi < 18) ↦ hE.2.2.2 1 (by decide) gi (by
      simpa [B1.sideGroupStart] using h1) (by simpa [B1.sideGroupStart] using h2)
    have h2 := fun gi (h1 : 18 ≤ gi) (h2 : gi < 24) ↦ hE.2.2.2 2 (by decide) gi (by
      simpa [B1.sideGroupStart] using h1) (by simpa [B1.sideGroupStart] using h2)
    interval_cases gi
    all_goals first
      | exact h0 _ (by decide)
      | exact h1 _ (by decide) (by decide)
      | exact h2 _ (by decide) (by decide)
  · rw [loadHolds_mul_gen_pow]
    have := h (236 + n) (by rw [length_expTableWordsW]; exact Nat.add_lt_add_left hn 236)
    rw [← List.getD_eq_getElem _ 0, expTableWordsW, List.getD_append_right _ _ _ _ (by omega),
      show 236 + n - expTableWords.length = n by omega, List.getD_eq_getElem _ _ (by simpa using hn),
      List.getElem_map, List.getElem_range] at this
    exact this

/-- The caller's buffers' addresses and the first word of the function's own. -/
structure VtBases where
  cur : ℕ
  zeta : ℕ
  dims : ℕ
  rows : ℕ
  sq : ℕ
  fpw : ℕ
  pool : ℕ
  chi : ℕ
  leaves : ℕ
  bcp : ℕ
  stream : ℕ
  own : ℕ

/-- The allocations' values, in order. -/
def vtAllocVars : List ℕ :=
  [34, 35, 36, 37] ++ ((List.range 6).flatMap fun t ↦ [vtShV t + 11, vtShV t + 15]) ++
    [767, 802, 822] ++ (List.range 3).map (fun b ↦ vtFwW b + 6) ++
    (List.range 51).map (fun i ↦ (vtPushSel.getD i default).2.2.1) ++
    (List.range 45).map (fun i ↦ (vtCountSel.getD i default).2.2.1) ++
    [val% «verify_tables» "zc_rounds", val% «verify_tables» "zc_cprod", val% «verify_tables» "zc_rk",
      val% «verify_tables» "zc_peq"]

theorem vtAllocVars_length : vtAllocVars.length = 122 := by decide

/-- **The allocations, by the kernel.** -/
theorem vt_allocs : (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.1) =
    vtAllocVars.map V.n := by decide +kernel

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- `|point|`. -/
def μ : ℕ := H.point.length

/-- Table `t`'s height. -/
def τ (t : ℕ) : ℕ := vtHt H.rows t

/-- The push side's offsets. -/
def offP : List ℕ := (stackOffsets (vtSizesP H.lm H.τ)).1

/-- The count side's offsets. -/
def offC : List ℕ := (stackOffsets (vtSizesC H.τ)).1

/-- The arguments. -/
noncomputable def args : List E :=
  [H.f.getD 0 0, H.f.getD 1 0, H.f.getD 2 0, H.f.getD 3 0, H.f.getD 4 0, ofK (addressOfIndex B.cur),
    (digestHalves H.pi).1, (digestHalves H.pi).2, ofK (addressOfIndex B.zeta), gen ^ H.μ,
    ofK (addressOfIndex B.dims), ofK (addressOfIndex B.rows), ofK (addressOfIndex B.sq),
    ofK (addressOfIndex B.fpw), H.beta, ofK (addressOfIndex B.pool), ofK (addressOfIndex B.chi),
    ofK (addressOfIndex B.leaves), ofK (addressOfIndex B.sq) * gen ^ winTabAt, ofK (addressOfIndex B.bcp),
    ofK (addressOfIndex B.stream)]

/-- `dims_g`'s words. -/
noncomputable def dimsW : List E := gen ^ H.lm :: (vtTauList H.τ).map (gen ^ ·)

/-- The stream words. -/
def curW : List E := H.xs4 ++ H.bcW ++ [H.nc] ++ H.xsR ++ H.evsT.flatten

/-- The public input's claims' values. -/
noncomputable def pcW : List E :=
  ([0, 1] : List (Fin 2)).map fun limb ↦
    multilinearEval [ofK ((digestHalves H.pi).1.limb limb),
      ofK ((digestHalves H.pi).2.limb limb)] [H.rm]

/-- `claim_pool`'s words: the bus's four, slots `4 ..< 175` unwritten by `verify_tables`, the
public input's two. -/
noncomputable def poolW : List E := H.xs4 ++ List.replicate 171 0 ++ H.pcW

/-- `chi`'s words: the challenges, last first. -/
noncomputable def chiW : List E := zcChis H.cap0 H.target H.xsR H.n

/-- **The caller's buffers.** -/
noncomputable def linL : TLay :=
  [(B.cur, H.curW), (B.zeta, H.point), (B.dims, H.dimsW), (B.rows, H.rows.map eOfNat),
    (B.sq, expTableWordsW), (B.fpw, H.weights), (B.pool, H.poolW), (B.chi, H.chiW),
    (B.leaves, H.values), (B.bcp, H.slots)]

/-- The shared tables' sizes, table by table: `8(n + 1)` and `4(n + 1)` words for a run of `n`. -/
def shSizes : List ℕ := (List.range 6).flatMap fun t ↦ [8 * (H.μ - H.τ t + 1), 4 * (H.μ - H.τ t + 1)]

/-- The shared tables' honest words, table by table. -/
def shW : List (List E) := (List.range 6).flatMap fun t ↦ [vtShEqW H.point H.τ t, vtShGW H.point H.τ t]

/-- The own buffers' sizes, in allocation order. -/
def sizes : List ℕ :=
  [24, 24, 24, 24] ++ H.shSizes ++ [34, H.μ, 153, 34, 34, 34] ++ List.replicate 96 9 ++
    [245, 35, 34, 35]

/-- **The own buffers' honest words**, in allocation order. -/
noncomputable def ownW : List (List E) :=
  [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ] ++ H.shW ++
    [vtIdxcW, H.point.map (1 + ·), vtIdxBufW H.point H.lm] ++
    (List.range 3).map (fun b ↦ offBits (H.offP.getD b 0)) ++
    (List.range 51).map (fun i ↦ offDigits (H.offP.getD (3 + i) 0)
      (H.τ (vtPushSel.getD i default).2.2.2.1)) ++
    (List.range 45).map (fun i ↦ offDigits (H.offC.getD i 0)
      (H.τ (vtCountSel.getD i default).2.2.2.1)) ++
    [(zcRoundsW H.cap0 H.target (ofK (addressOfIndex B.cur) * gen ^ 13 * gen ^ 2) H.xsR H.n).take 245 ++
        List.replicate (245 - 7 * (H.n + 1)) 0,
      (zcCprodW H.cap0 H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.cap0 H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0]

/-- The own buffers' bases. -/
def ownB : List ℕ := LeanVM.Guest.Memory.bases B.own H.sizes

/-- **The own buffers at the bump allocator's positions.** -/
noncomputable def ownL : TLay := (H.ownB B).zip (H.ownW B)

end VtHonest

/-- **What the oracle answers**: the allocations' pointers, the witnesses (the grind's windows of
its permutation's cell `1` among them), the callees' returns. -/
structure VtWOk (H : VtHonest) (B : VtBases) (w : ℕ → E) : Prop where
  alloc : ∀ j < 122, w (vtAllocVars.getD j 0) = ofK (addressOfIndex ((H.ownB B).getD j 0))
  pads : ∀ t < 6, w (vtPadV t) = paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t) ∧
    w (vtPadV t + 1) = PadLead (H.τ t) (vtRw H.rows t) ∧
    w (vtPadV t + 2) = PadRest (H.τ t) (vtRw H.rows t)
  w700 : w 803 = 0
  w2544 : w (val% «verify_tables» "g_zc_n") = gen ^ H.n
  hwI : w 854 = indexMle (H.point.take H.lm) ∧ w 882 = indexMle (H.point.take 19)
  hwF : ∀ b < 3, w (vtFwW b + 10) = blockSel (vtSizesP H.lm H.τ) H.μ b H.point ∧
    w (vtFwW b + 11) = gen ^ H.offP.getD b 0
  hwP : ∀ i < 51, w (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1) =
      blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point ∧
    w (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1 + 1) =
      gen ^ H.offP.getD (3 + i) 0
  hw1 : (List.range 8).map (fun i ↦ w (1572 + i)) = (vtBcR1 (vtF0 (H.args B) H.xs4) H.bcW).1 ++
    [(H.args B).getD 5 0 * gen ^ 7 * gen ^ 2, (vtBcR1 (vtF0 (H.args B) H.xs4) H.bcW).2.1,
      (vtBcR1 (vtF0 (H.args B) H.xs4) H.bcW).2.2]
  hw2 : (List.range 8).map (fun i ↦ w (1580 + i)) = (vtBcR2 (vtF0 (H.args B) H.xs4) H.bcW).1 ++
    [(H.args B).getD 5 0 * gen ^ 7 * gen ^ 2 * gen ^ 2, (vtBcR2 (vtF0 (H.args B) H.xs4) H.bcW).2.1,
      (vtBcR2 (vtF0 (H.args B) H.xs4) H.bcW).2.2]
  hw3 : (List.range 8).map (fun i ↦ w (1588 + i)) = (vtBcR3 (vtF0 (H.args B) H.xs4) H.bcW).1 ++
    [(H.args B).getD 5 0 * gen ^ 7 * gen ^ 2 * gen ^ 2 * gen ^ 2,
      (vtBcR3 (vtF0 (H.args B) H.xs4) H.bcW).2.1, (vtBcR3 (vtF0 (H.args B) H.xs4) H.bcW).2.2]
  hwC : ∀ i < 45, w (vtSelE (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) = blockSel (vtSizesC H.τ) H.μ i H.point ∧
    w (vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1 + 1) =
      gen ^ H.offC.getD i 0
  hwin : ∀ j ≤ gcW 2, w ((val% «verify_tables» "wins[0]") + j) = gcWin 2 (cellsOfState H.ns false 1) j

end
end LeanVM.Guest.B1.Tables
