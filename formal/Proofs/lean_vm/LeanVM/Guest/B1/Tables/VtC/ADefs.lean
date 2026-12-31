/-
  LeanVM.Guest.B1.Tables.VtC.ADefs

  `verify_tables`' honest memory and oracle: the caller's buffers, its own buffers in allocation
  order at the bump allocator's positions, and the oracle's words.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Core.Memory.Straight
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Tables.VtC.BAll
public import LeanVM.Guest.B1.Tables.VtC.SAll
public import LeanVM.Guest.B1.Selectors.LayoutBasic
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# Strided buffers

`getD_flatMap_const`: a flattening of blocks of `S` words holds block `i` at `S·i`.

`vtShEqW`, `vtShGW`: table `t`'s shared selector tables' buffers (`shared_eq[t]`, `shared_g[t]`):
nibble `j`'s eq levels (stride `32`) and `g`-power table (stride `16`) of the run of `|point| − τ_t`
coordinates above `τ_t`. `vt_runTables`, `vt_runPads`: they give `RunTables`, `RunPads`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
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

`VtBases`: the state run `fs0` points at and the caller's buffers' addresses (the cursor, `zeta`, `dims_g`,
`table_rows`, `g_squares` (the exponent table), `fp_w`, `claim_pool`, `chi`, `idxc_tab`,
`gkr_leaves`, `stream`). `VtHonest.args`: the 16
arguments. `VtHonest.linL`: the caller's buffers' honest words. `vtAllocVars`: the `vtNOwn` allocations' values,
in order (`vt_allocs`, by the kernel); `VtHonest.sizes`, `VtHonest.ownW tr`: their sizes and honest words, the
round records naming the sponge states by `tr`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure blockSel)

@[expose] public section

/-- The exponent table's words and its bit windows (`exponent_tables`). -/
def expTableWordsW : List E := expTableWords ++ (List.range (2 ^ winTabBits)).map eOfNat

theorem length_expTableWordsW : expTableWordsW.length = winTabAt + 2 ^ winTabBits := by
  simp [expTableWordsW, expTableWords, length_etWordsN, winTabAt]

/-- **The exponent table holds what `verify_tables` reads of it.** -/
theorem vt_expTablesAt {rd : Reader} {sq : E} (h : ReadsAt rd sq expTableWordsW) :
    ExpTablesAt rd sq := by
  have hl : expTableWords.length = winTabAt := by simp [expTableWords, length_etWordsN, winTabAt]
  have hE : ExpTables rd sq := (expTables_iff_words _ _).2 fun o ho ↦ by
    have := h o (by rw [length_expTableWordsW]; exact Nat.lt_add_right _ ho)
    rw [← List.getD_eq_getElem _ 0, expTableWordsW, List.getD_append _ _ _ _ (by rw [hl]; exact ho)] at this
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
    have h0 := fun gi (h1 : gi < 10) ↦ hE.2.2.2 0 (by decide) gi (by simp [B1.sideGroupStart]) (by
      simpa [B1.sideGroupStart] using h1)
    have h1 := fun gi (h1 : 10 ≤ gi) (h2 : gi < 20) ↦ hE.2.2.2 1 (by decide) gi (by
      simpa [B1.sideGroupStart] using h1) (by simpa [B1.sideGroupStart] using h2)
    have h2 := fun gi (h1 : 20 ≤ gi) (h2 : gi < 26) ↦ hE.2.2.2 2 (by decide) gi (by
      simpa [B1.sideGroupStart] using h1) (by simpa [B1.sideGroupStart] using h2)
    interval_cases gi
    all_goals first
      | exact h0 _ (by decide)
      | exact h1 _ (by decide) (by decide)
      | exact h2 _ (by decide) (by decide)
  · rw [loadHolds_mul_gen_pow]
    have := h (winTabAt + n) (by rw [length_expTableWordsW]; exact Nat.add_lt_add_left hn winTabAt)
    rw [← List.getD_eq_getElem _ 0, expTableWordsW, List.getD_append_right _ _ _ _ (by omega),
      show winTabAt + n - expTableWords.length = n by omega, List.getD_eq_getElem _ _ (by simpa using hn),
      List.getElem_map, List.getElem_range] at this
    exact this

/-- **The deployed shapes.** -/
structure VtShape (H : VtHonest) : Prop where
  hlm : H.lm ≤ 32
  hlmμ : H.lm ≤ H.point.length
  h19 : 19 ≤ H.point.length
  hμ33 : H.point.length < 33
  hr : H.rows.length = 6
  hτ31 : ∀ t < 6, vtHt H.rows t < 31
  hτμ : ∀ t < 6, vtHt H.rows t ≤ H.point.length
  hwl : H.weights.length = 16
  hll : H.values.length = 3
  hfitP : ((vtSizesP H.lm (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hfitC : ((vtSizesC (vtHt H.rows)).map (2 ^ ·)).sum ≤ 2 ^ H.point.length
  hbc : H.bc.length = 2 ^ 23

/-- The caller's buffers' addresses, the state run `fs0` points at first, and the first word of
the function's own. -/
structure VtBases where
  fsE : ℕ
  cur : ℕ
  zeta : ℕ
  dims : ℕ
  rows : ℕ
  sq : ℕ
  fpw : ℕ
  pool : ℕ
  chi : ℕ
  idxc : ℕ
  leaves : ℕ
  stream : ℕ
  own : ℕ

/-- The allocations' values, in order: the block groups' four, the shared tables, `zeta1`,
`block_index_mle`, the framework blocks' offset bits, the push and count blocks' digits, the table
sumcheck's four. -/
def vtAllocVars : List ℕ :=
  [val% «verify_tables» "group_key", val% «verify_tables» "group_size", val% «verify_tables» "group_base",
    val% «verify_tables» "group_order"] ++ ((List.range 6).flatMap fun t ↦ [vtShV t + 11, vtShV t + 15]) ++
    [val% «verify_tables» "zeta1", val% «verify_tables» "block_index_mle"] ++
    (List.range 4).map (fun b ↦ vtFwW b + 6) ++
    (List.range lit% nTableBlocks).map (fun i ↦ (vtPushSel.getD i default).2.2.1) ++
    (List.range lit% nCountBlocks).map (fun i ↦ (vtCountSel.getD i default).2.2.1) ++
    [val% «verify_tables» "zc_rounds", val% «verify_tables» "zc_cprod", val% «verify_tables» "zc_rk",
      val% «verify_tables» "zc_peq"]

/-- The first count block's digits among the allocations: past the group sort's four, the shared tables' twelve,
`zeta1`, `block_index_mle`, the framework blocks' four and the push blocks' digits. -/
abbrev vtOwnC : ℕ := 22 + nTableBlocks

/-- The table sumcheck's first buffer among the allocations (its rounds; then the running products, the
challenges and the prefix products). -/
abbrev vtOwnZ : ℕ := vtOwnC + nCountBlocks

/-- The allocations. -/
abbrev vtNOwn : ℕ := vtOwnZ + 4

theorem vtAllocVars_length : vtAllocVars.length = lit% vtNOwn := by decide +kernel

/-- **The allocations, by the kernel.** -/
theorem vt_allocs : (vtPre.filterMap LeanVM.Core.Memory.Stmt.allocSz).map (fun x ↦ x.1) =
    vtAllocVars.map V.n := by decide +kernel

/-- The cursor the table sumcheck's rounds start at: past the bytecode's value. -/
noncomputable def vtCurZ (B : VtBases) : E := ofK (addressOfIndex (B.cur + 6))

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
  [ofK (addressOfIndex B.fsE), ofK (addressOfIndex B.cur), (digestHalves H.pi).1, (digestHalves H.pi).2,
    ofK (addressOfIndex B.zeta), gen ^ H.μ, ofK (addressOfIndex B.dims), ofK (addressOfIndex B.rows),
    ofK (addressOfIndex B.sq), ofK (addressOfIndex B.fpw), H.beta, ofK (addressOfIndex B.pool),
    ofK (addressOfIndex B.chi), ofK (addressOfIndex B.idxc), ofK (addressOfIndex B.leaves),
    ofK (addressOfIndex B.stream)]

/-- `dims_g`'s words. -/
noncomputable def dimsW : List E := gen ^ H.lm :: (vtTauList H.τ).map (gen ^ ·)

/-- The stream words. -/
noncomputable def curW : List E := H.words

/-- `claim_pool`'s words: the bus's `N_BUS_CLAIMS` and `N_COL_EVALS` slots `verify_tables` leaves
unwritten. -/
noncomputable def poolW : List E := H.xs5 ++ List.replicate nColEvals 0

/-- `chi`'s words: the challenges, last first. -/
noncomputable def chiW : List E := zcChis H.Sz H.target H.xsR H.n

/-- **The caller's buffers.** -/
noncomputable def linL : TLay :=
  [(B.fsE, cellsList H.S), (B.cur, H.curW), (B.zeta, H.point), (B.dims, H.dimsW), (B.rows, H.rows.map eOfNat),
    (B.sq, expTableWordsW), (B.fpw, H.weights), (B.pool, H.poolW), (B.chi, H.chiW),
    (B.idxc, vtIdxcW), (B.leaves, H.values)]

/-- **The caller's buffers**, the state run `fs0` points at holding any `S₀` (`verify_tables` reads
only its capacity cells). -/
noncomputable def linLAt (S₀ : KeccakState) : TLay := (B.fsE, cellsList S₀) :: (H.linL B).tail

/-- The shared tables' sizes, table by table: `8(n + 1)` and `4(n + 1)` words for a run of `n`. -/
def shSizes : List ℕ := (List.range 6).flatMap fun t ↦ [8 * (H.μ - H.τ t + 1), 4 * (H.μ - H.τ t + 1)]

/-- The shared tables' honest words, table by table. -/
def shW : List (List E) := (List.range 6).flatMap fun t ↦ [vtShEqW H.point H.τ t, vtShGW H.point H.τ t]

/-- The own buffers' sizes, in allocation order. -/
def sizes : List ℕ :=
  [26, 26, 26, 26] ++ H.shSizes ++ [H.μ, lit% nBlocks, 34, 34, 34, 34] ++ List.replicate lit% (nTableBlocks + nCountBlocks) 9 ++
    [105, 35, 34, 35]

/-- **The own buffers' honest words**, in allocation order, the round records naming the sponge
states by `tr`. -/
noncomputable def ownW (tr : ℕ → E) : List (List E) :=
  [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ] ++ H.shW ++
    [H.point.map (1 + ·), vtIdxBufW H.point H.lm] ++
    (List.range 4).map (fun b ↦ offBits (H.offP.getD b 0)) ++
    (List.range lit% nTableBlocks).map (fun i ↦ offDigits (H.offP.getD (4 + i) 0)
      (H.τ (vtPushSel.getD i default).2.2.2.1)) ++
    (List.range lit% nCountBlocks).map (fun i ↦ offDigits (H.offC.getD i 0)
      (H.τ (vtCountSel.getD i default).2.2.2.1)) ++
    [(zcRoundsW tr H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
        List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0]

/-- Where the tables' column evaluations start in the stream: after the framework's five words,
the bytecode's value and the table sumcheck's rounds. -/
def cewAt : ℕ := 6 + 3 * H.n

/-- **What `verify_tables` returns**: a pointer to a run of the state after the challenge of
`keccak_claims`, the cursor past its words, `g^n`, the bytecode's value, that challenge and
where the column evaluations start; the run is its returned layout. -/
noncomputable def vtOut (rets : List E) (L : TLay) : Prop :=
  ∃ q, rets = [ofK (addressOfIndex q), ofK (addressOfIndex B.cur) * gen ^ H.words.length, gen ^ H.n,
    H.bv, H.rWord, ofK (addressOfIndex B.cur) * gen ^ H.cewAt] ∧ L = [(q, cellsList H.S')]

end VtHonest

/-- An honest tables run's `n` is at most its point's length. -/
theorem vtAB_n_le {H : VtHonest} (hs : VtShape H) : H.n ≤ H.point.length := by
  unfold VtHonest.n
  have hh : (tableHeightsOf H.rows).length = 6 := by
    unfold tableHeightsOf; simp [hs.hr, tableLogFloors]
  have : ∀ x ∈ tableHeightsOf H.rows, x ≤ H.point.length := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have := hs.hτμ t (by omega)
    simpa [vtHt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this
  generalize tableHeightsOf H.rows = l at this
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact max_le (ih fun x hx ↦ this x (List.mem_append_left _ hx)) (this a (by simp))

end
end LeanVM.Guest.B1.Tables
