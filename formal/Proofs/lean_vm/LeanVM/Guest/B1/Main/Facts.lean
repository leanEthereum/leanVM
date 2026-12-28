/-
  LeanVM.Guest.B1.Main.Facts

  What a run of `main`'s body gives (`MainFacts`), from its facts checked by evaluation, the
  digest family's statements and the loops'.
-/

module

public import LeanVM.Guest.B1.Main.Body
public import LeanVM.Guest.B1.Main.LoopsC
import LeanVM.Guest.B1.Main.LeanPcsPin
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.B1.Bits.Meaning
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Semantics.Lemmas
import Mathlib.Tactic.NormNum

/-!
# `main`'s facts

`main_facts`: on a memory image, a run of `main`'s body (under a call relation `C` that unfolds
and lies below `coreProgram.Rel`) gives
`MainFacts`: the counts as powers of `g` (`lg σ v`, the exponent of `σ (.n v)`) with their
bounds, the region sizes, the exponent tables, the declared lists' digests, the byte table, every
raw signature's, every raw leanPCS statement's, the merge's and every child's iteration, the padding of the leanPCS table's slots,
the node's own DA digest slot (the direct DA check's
claim's root and `z`'s low and top limbs hashed, or zeros), the running counts, the picked DA slot (`da_pick`, the node's own with a
direct DA check) and its two cells, the leaf's or the batching's deferred claim, and the
statement's digest in the public input cells. The signature checks, the DA check, the child
proofs' checks and the batching stay calls of `C`; the other calls are `coreProgram.Rel`'s.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## Exponents -/

/-- The exponent of `main`'s value `v`. -/
@[irreducible] noncomputable def lg (σ : Val) (v : ℕ) : ℕ := gLog (σ (.n v))

theorem pow_lg {σ : Val} {v e : ℕ} (he : e < 2 ^ 34) (h : σ (.n v) = gen ^ e) :
    σ (.n v) = gen ^ lg σ v ∧ lg σ v = e := by
  have : lg σ v = e := by rw [lg, h, gLog_gen_pow he]
  exact ⟨by rw [this]; exact h, this⟩

/-! ## The facts -/

set_option maxRecDepth 100000 in
/-- `tabs = g_squares · g^WIN_TAB_AT`'s word. -/
theorem word_winTab : word 133823759239872512 0 = gen ^ winTabAt := by
  show _ = gen ^ 236
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- **What a run of `main`'s body gives.** The count of value `k` is `g^(lg σ k)`: `n_lx`, `n_xdup`,
`n_raw_x`, `n_ls`, `n_sdup`, `n_raw_s`, `n_pc`, `n_pdup`, `n_raw_p`, `n_merge`, `n_children`, `n_direct_da` at
`k = 0` to `11`. -/
structure MainFacts (C : CallRel) (rd : Reader) (σ : Val) : Prop where
  counts : ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8], σ (.n v) = gen ^ lg σ v ∧ lg σ v < 2 ^ 32
  kids : σ (.n (val% «main» "n_children")) = gen ^ lg σ 10 ∧ lg σ 10 ≤ 32
  direct : σ (.n (val% «main» "n_direct_da")) = gen ^ lg σ 11 ∧ lg σ 11 ≤ 1
  /-- At most one raw leanPCS statement. -/
  rawpOne : lg σ 8 ≤ 1
  /-- At most one merge. -/
  mergeOne : σ (.n (val% «main» "n_merge")) = gen ^ lg σ 9 ∧ lg σ 9 ≤ 1
  lxs : σ (.n (val% «main» "lx_slots_g")) = gen ^ (lg σ 0 + lg σ 1)
  lss : σ (.n (val% «main» "lean_sphincs_slots_g")) = gen ^ (lg σ 3 + lg σ 4)
  pcs : σ (.n (val% «main» "pc_slots_g")) = gen ^ (lg σ 6 + lg σ 7)
  total : σ (.n (val% «main» "n_total_g")) = gen ^ (lg σ 0 + lg σ 1 + (lg σ 3 + lg σ 4) + (lg σ 6 + lg σ 7)) ∧
    lg σ 0 + lg σ 1 + (lg σ 3 + lg σ 4) + (lg σ 6 + lg σ 7) < 2 ^ 32
  /-- The counts and the number of slots are addresses of the memory (`assert_gpow`; the raw leanPCS
  statements' count, `1` or `g`, is one of the public input's two). -/
  addr : ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, val% «main» "n_total_g"], ∃ t, LoadHolds rd (σ (.n v)) 0 t
  exp : ExpTables rd (σ (.n (val% «main» "g_squares")))
  win : ExpWinTab rd (σ (.n (val% «main» "g_squares")))
  split : ExpSplitTab rd (σ (.n (val% «main» "g_squares")))
  xlist : ClaimListOut rd (σ (.n (val% «main» "lx_table"))) (lg σ 0) [σ (.n (val% «main» "xd_0")), σ (.n (val% «main» "xd_1"))]
  slist : ClaimListOut rd (σ (.n (val% «main» "lean_sphincs_table"))) (lg σ 3) [σ (.n (val% «main» "sd_0")), σ (.n (val% «main» "sd_1"))]
  plist : ClaimListOut rd (σ (.n (val% «main» "pc_table"))) (lg σ 6) [σ (.n (val% «main» "pd_0")), σ (.n (val% «main» "pd_1"))]
  bytes : Sig.ByteBits rd (tabsW σ)
  /-- The regions' last slots. -/
  lxl : σ (.n (val% «main» "lx_last_g")) * gen ^ slotCells = gen ^ (slotCells * (lg σ 0 + lg σ 1))
  lsl : σ (.n (val% «main» "lean_sphincs_last_g")) * gen ^ slotCells = gen ^ (slotCells * (lg σ 3 + lg σ 4))
  pcl : σ (.n (val% «main» "pc_last_g")) * gen ^ slotCells = gen ^ (slotCells * (lg σ 6 + lg σ 7))
  /-- The first marks of the raw leanSPHINCS signatures and of the raw leanPCS statement. -/
  spm : σ (.n (val% «main» "sp_marks")) = markE * gen ^ lg σ 2
  pcm : σ (.n (val% «main» "pc_marks")) = markE * gen ^ (lg σ 2 + lg σ 5)
  rawx : ∀ i < lg σ 2, C fn_idx% «main_loop3» (gen ^ i :: rawXArgs σ) []
  raws : ∀ j < lg σ 5, C fn_idx% «main_loop4» (gen ^ j :: rawSArgs σ) []
  /-- The raw leanPCS statement. -/
  rawp : ∀ j < lg σ 8, RawPStepC C rd (σ (.n (val% «main» "pc_last_g"))) (σ (.n (val% «main» "pc_marks")))
    (σ (.n (val% «main» "pc_table"))) (tabsW σ) (gen ^ j)
  /-- Every slot of the leanPCS table holds nothing past a statement's `40` bytes (`main_loop6`). -/
  leanPcsPad : ∀ s < lg σ 6 + lg σ 7, LeanPcsPadAt rd (σ (.n (val% «main» "pc_table"))) s
  own : σ (.n (val% «main» "own_da")) = σ (.n (val% «main» "da_digests")) * gen ^ (2 * lg σ 10)
  da : lg σ 11 = 1 →
    C fn_idx% «da_verify» [tabsW σ] [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))] ∧
    LoadHolds rd (σ (.n (val% «main» "own_da"))) 0
      (digestHalves (keccak256 (cellsBytes [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")),
        E.ofLimbs ((σ (.n (val% «main» "z"))).limb 0) ((σ (.n (val% «main» "z"))).limb 1) 0, ofK ((σ (.n (val% «main» "z"))).limb 2)]))).1 ∧
    LoadHolds rd (σ (.n (val% «main» "own_da"))) 1
      (digestHalves (keccak256 (cellsBytes [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")),
        E.ofLimbs ((σ (.n (val% «main» "z"))).limb 0) ((σ (.n (val% «main» "z"))).limb 1) 0, ofK ((σ (.n (val% «main» "z"))).limb 2)]))).2
  daz : lg σ 11 = 0 → LoadHolds rd (σ (.n (val% «main» "own_da"))) 0 0 ∧ LoadHolds rd (σ (.n (val% «main» "own_da"))) 1 0
  written0 : LoadHolds rd (σ (.n (val% «main» "written"))) 0 (markE * gen ^ (lg σ 2 + lg σ 5 + lg σ 8 + lg σ 9))
  /-- The merge's mark and the children's first mark, over `MARK`. -/
  mgm : σ (.n (val% «main» "merge_marks")) = markE * gen ^ (lg σ 2 + lg σ 5 + lg σ 8)
  cmg : σ (.n (val% «main» "child_marks_g")) = gen ^ (lg σ 2 + lg σ 5 + lg σ 8 + lg σ 9)
  /-- The merge. -/
  merge : ∀ j < lg σ 9, MergeStepC C rd (σ (.n (val% «main» "pc_last_g"))) (σ (.n (val% «main» "merge_marks")))
    (σ (.n (val% «main» "child_marks_g"))) (σ (.n (val% «main» "pc_table"))) (tabsW σ) (gen ^ j)
  children : ∀ c < lg σ 10, KidStepC C rd (σ (.n (val% «main» "written"))) (σ (.n (val% «main» "lx_table"))) (σ (.n (val% «main» "lx_slots_g")))
    (σ (.n (val% «main» "lean_sphincs_table"))) (σ (.n (val% «main» "lean_sphincs_slots_g"))) (σ (.n (val% «main» "pc_table"))) (σ (.n (val% «main» "pc_slots_g")))
    (σ (.n (val% «main» "child_carried"))) (σ (.n (val% «main» "da_digests"))) (σ (.n (val% «main» "fiat_shamir_iv[0]"))) (σ (.n (val% «main» "fiat_shamir_iv[1]")))
    (σ (.n (val% «main» "child_pi"))) (σ (.n (val% «main» "g_squares"))) (σ (.n (val% «main» "child_fresh"))) (gen ^ c)
  writtenN : LoadHolds rd (σ (.n (val% «main» "written"))) (lg σ 10) (markE * σ (.n (val% «main» "n_total_g")))
  pick : σ (.n (val% «main» "da_pick")) = gen ^ lg σ (val% «main» "da_pick") ∧ lg σ (val% «main» "da_pick") ≤ lg σ 10 ∧
    (lg σ 11 = 1 → lg σ (val% «main» "da_pick") = lg σ 10)
  picked : σ (.n (val% «main» "da")) = σ (.n (val% «main» "da_digests")) * gen ^ (2 * lg σ (val% «main» "da_pick"))
  leaf : lg σ 10 = 0 → ∀ k < 23, LoadHolds rd (σ (.n (val% «main» "defer_stmt"))) k 0
  agg : lg σ 10 ≠ 0 → C fn_idx% «aggregate_claims»
    [σ (.n (val% «main» "n_children")), σ (.n (val% «main» "child_pi")), σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")), σ (.n (val% «main» "defer_stmt"))] []
  dacells : LoadHolds rd (σ (.n (val% «main» "da"))) 0 (σ (.n (val% «main» "own_0~2"))) ∧ LoadHolds rd (σ (.n (val% «main» "da"))) 1 (σ (.n (val% «main» "own_0~3")))
  stmt : coreProgram.Rel rd fn_idx% «statement_digest»
    [σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "xd_0")), σ (.n (val% «main» "xd_1")), σ (.n (val% «main» "sd_0")), σ (.n (val% «main» "sd_1")), σ (.n (val% «main» "pd_0")), σ (.n (val% «main» "pd_1")), σ (.n (val% «main» "own_0~2")), σ (.n (val% «main» "own_0~3")), σ (.n (val% «main» "defer_stmt"))]
    [σ (.n (val% «main» "own_0")), σ (.n (val% «main» "own_1"))]
  pub : LoadHolds rd 1 0 (σ (.n (val% «main» "own_0"))) ∧ LoadHolds rd 1 1 (σ (.n (val% «main» "own_1")))

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

theorem noRet_mDa : Stmt.noRetList mDa = true := by decide +kernel

theorem noRet_mDaZ : Stmt.noRetList mDaZ = true := by decide +kernel

theorem noRet_mLeaf : Stmt.noRetList mLeaf = true := by decide +kernel

theorem noRet_mAgg : Stmt.noRetList mAgg = true := by decide +kernel

theorem gen_add_one_ne : gen + (1 : E) ≠ 0 := by
  intro h
  have h1 : gen ^ 1 = gen ^ 0 := by rw [pow_one, pow_zero]; exact e_add_eq_zero_iff.mp h
  exact absurd (gen_pow_inj' (by norm_num) (by norm_num) h1) (by norm_num)

/-- **The facts of a run of `main`'s body**, on a memory image read through a table's reader,
given `exponent_tables`' (B1-a) and `claim_list_digest`'s statements. -/
theorem main_facts {rd : Reader} {C : CallRel} (hC : Unfolds rd C)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hm : MemOk rd) (hexp : exponent_tables_Spec)
    (hcld : Digest.claim_list_digest_sound_Spec)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, RawXOut C rd args cl sig)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, RawSOut C rd args cl sig)
    {σ : Val} (h : Stmt.HoldsList C rd σ (Fn.body fn% «main») False (fun rs => rs = [])) :
    MainFacts C rd σ := by
  have hexp' : ∀ a r, coreProgram.Rel rd fn_idx% «exponent_tables» a r → MeaningExponentTables rd a r := by
    obtain ⟨κ, -, hκ, L, rfl⟩ := hm
    exact hexp.1 hκ L
  rw [main_shape] at h
  simp only [List.append_assoc, holdsList_append] at h
  have hP := pre_ok
  have hD := da_ok
  have hZ := daZ_ok
  have hM := mid_ok
  have hL := leaf_ok
  have hQ := post_ok
  simp only [preOk, Bool.and_eq_true, and_assoc, List.all_eq_true, List.mem_range] at hP
  simp only [daOk, Bool.and_eq_true, and_assoc] at hD
  simp only [daZOk, Bool.and_eq_true, and_assoc] at hZ
  simp only [midOk, Bool.and_eq_true, and_assoc] at hM
  simp only [leafOk, Bool.and_eq_true, and_assoc, List.all_eq_true, List.mem_range] at hL
  simp only [postOk, Bool.and_eq_true, and_assoc] at hQ
  obtain ⟨pflat, prc, prc8, prcM, prc9, prc10, prcT, pmx, pms, pmp, pmT0, pmT, pexp, pxl, psl, ppl, pxz, psz, ppz,
    pcx, pxl', pcs, psl', pcp, ppl', pcm, psm, ppm, pl3, pcw4, pmw4, pl4, pcw5, pmw5, pl5,
    plPin, pmod0, pmod, pa63, pc63⟩ := hP
  obtain ⟨dflat, dct, dmt, dver, -⟩ := hD
  obtain ⟨zflat, zc0, zl0, zc1, zl1⟩ := hZ
  obtain ⟨mflat, mm0, mmW, ml1, ml5, mmN, mlN, mcm, mmt, meq, ml6, mgM, mcm0, mcmc, mcmm, mtc, mtm, ml9, mrc, map,
    mad, mc1, mmz, mc0, mae, mmd0, mmd, mal, mcl⟩ := hM
  obtain ⟨lflat, lzero, -, aflat, acall⟩ := hL
  obtain ⟨qflat, qld0, qld1, qsd, qc1, ql1, qe1, qc2, ql2, qe2⟩ := hQ
  -- the blocks
  obtain ⟨hpre, h⟩ := holdsList_flat mPre (List.all_eq_true.mpr pflat) _ _ h
  simp only [Stmt.HoldsList] at h
  rw [holds_ite_noRet _ _ _ noRet_mDa noRet_mDaZ] at h
  obtain ⟨⟨-, hdz, hdn⟩, h⟩ := h
  obtain ⟨hmid, h⟩ := holdsList_flat mMid mflat _ _ h
  rw [holds_ite_noRet _ _ _ noRet_mLeaf noRet_mAgg] at h
  obtain ⟨⟨-, hlz, hln⟩, h⟩ := h
  obtain ⟨hpost, -⟩ := holdsList_flat mPost qflat _ _ h
  have hpm : ∀ s ∈ mPre ++ mMid, Stmt.Holds C rd σ s True (fun rs => rs = []) := fun s hs =>
    (List.mem_append.mp hs).elim (hpre s) (hmid s)
  have atP := atoms_of_flat hpre
  have atM := atoms_of_flat hmid
  have atQ := atoms_of_flat hpost
  -- the counts
  obtain ⟨e8, he8, h8⟩ := rcConst_sound hm (by norm_num) word_g1 prc8 atP
  obtain ⟨l8, r8⟩ := pow_lg (by omega) h8
  have hcl : ∀ v < 9, σ (.n v) = gen ^ lg σ v ∧ lg σ v < 2 ^ 32 := fun v hv => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hv8 | rfl
    · obtain ⟨e, he, hv'⟩ := load_gpow hm (touch_sound (prc v hv8) atP)
      obtain ⟨h1, h2⟩ := pow_lg (by omega) hv'
      exact ⟨h1, by omega⟩
    · exact ⟨l8, by omega⟩
  obtain ⟨e9, he9, h9⟩ := rcConst_sound hm (by norm_num) word_g32 prc9 atP
  obtain ⟨e10, he10, h10⟩ := rcConst_sound hm (by norm_num) word_g1 prc10 atP
  obtain ⟨eT, heT, hT⟩ := load_gpow hm (touch_sound prcT atP)
  obtain ⟨eM, heM, hM'⟩ := rcConst_sound hm (by norm_num) word_g1 prcM atP
  obtain ⟨lM, rM⟩ := pow_lg (by omega) hM'
  obtain ⟨l9, r9⟩ := pow_lg (by omega) h9
  obtain ⟨l10, r10⟩ := pow_lg (by omega) h10
  obtain ⟨c0, b0⟩ := hcl 0 (by omega)
  obtain ⟨c1, b1⟩ := hcl 1 (by omega)
  obtain ⟨c2, b2⟩ := hcl 2 (by omega)
  obtain ⟨c3, b3⟩ := hcl 3 (by omega)
  obtain ⟨c4, b4⟩ := hcl 4 (by omega)
  obtain ⟨c5, b5⟩ := hcl 5 (by omega)
  obtain ⟨c6, b6⟩ := hcl 6 (by omega)
  obtain ⟨c7, b7⟩ := hcl 7 (by omega)
  obtain ⟨c8, b8⟩ := hcl 8 (by omega)
  have hlxs : σ (.n (val% «main» "lx_slots_g")) = gen ^ (lg σ 0 + lg σ 1) := by
    rw [isMul_sound pmx atP, c0, c1, pow_add]
  have hlss : σ (.n (val% «main» "lean_sphincs_slots_g")) = gen ^ (lg σ 3 + lg σ 4) := by
    rw [isMul_sound pms atP, c3, c4, pow_add]
  have hpcs : σ (.n (val% «main» "pc_slots_g")) = gen ^ (lg σ 6 + lg σ 7) := by
    rw [isMul_sound pmp atP, c6, c7, pow_add]
  have htot : σ (.n (val% «main» "n_total_g")) =
      gen ^ (lg σ 0 + lg σ 1 + (lg σ 3 + lg σ 4) + (lg σ 6 + lg σ 7)) := by
    rw [isMul_sound pmT atP, isMul_sound pmT0 atP, hlxs, hlss, hpcs, ← pow_add, ← pow_add]
  have hTe := gen_pow_inj (by omega) (by omega) (hT.symm.trans htot)
  have hown : σ (.n (val% «main» "own_da")) = σ (.n (val% «main» "da_digests")) * gen ^ (2 * lg σ 10) := by
    rw [isMul_sound pmod atP, isMul_sound pmod0 atP, l9, ← pow_add, two_mul]
  -- the pick
  obtain ⟨p, hp, hbl⟩ := rcDir_sound hm mrc atM
  have hkg : σ (.n (val% «main» "n_children")) * gen = gen ^ (lg σ 10 + 1) := by
    rw [l9, pow_succ]
  have hplt := belowLog_lt (by omega) hkg hbl
  obtain ⟨lp, rp⟩ := pow_lg (by omega) hp
  -- the loops
  have hguard3 := guard_soundC pl3 hpre
  have hguard4 := guard_soundC pl4 hpre
  have hguard5 := guard_soundC pl5 hpre
  -- a table's size, `SLOT_CELLS` cells a slot, and its last slot
  have hsize : ∀ {z a b : ℕ}, a < 9 → b < 9 →
      (monoOf (atomsIn mPre) 40 (.n z)).isPerm
        (List.replicate slotCells (.n a) ++ List.replicate slotCells (.n b)) = true →
      σ (.n z) = gen ^ (slotCells * (lg σ a + lg σ b)) := by
    intro z a b ha hb hp
    rw [mono_sound atP 40, ((List.isPerm_iff.mp hp).map σ).prod_eq]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    rw [(hcl a ha).1, (hcl b hb).1, ← mul_pow, ← pow_add, ← pow_mul, mul_comm]
  have hlast : ∀ {z l c : V} {n : ℕ}, σ z = gen ^ (slotCells * n) → Atom.mul z l c ∈ atomsIn mPre →
      (atomsIn mPre).any (isConstAt c 64 0) = true → σ l * gen ^ slotCells = gen ^ (slotCells * n) := by
    intro z l c n hz hmul hc
    have hl : σ z = σ l * σ c := atP _ hmul
    rw [← hz, hl, const_sound hc atP, show word 64 0 = gen ^ slotCells from
      word_two_pow (a := 6) (by decide)]
  have hspm : σ (.n (val% «main» "sp_marks")) = markE * gen ^ lg σ 2 := by
    have hc : σ (.n (val% «main» "sp_marks~0")) = markE := atP _ (of_decide_eq_true pcm)
    rw [isMul_sound psm atP, hc, c2]
  have hpcm : σ (.n (val% «main» "pc_marks")) = markE * gen ^ (lg σ 2 + lg σ 5) := by
    rw [isMul_sound ppm atP, hspm, c5, mul_assoc, ← pow_add]
  have ht4 : σ (.n (val% «main» "s57#4")) = tabsW σ := by
    rw [isMul_sound pmw4 atP, const_sound pcw4 atP]; rfl
  have ht5 : σ (.n (val% «main» "s59#4")) = tabsW σ := by
    rw [isMul_sound pmw5 atP, const_sound pcw5 atP]; rfl
  have hbytes : Sig.ByteBits rd (tabsW σ) := by
    intro v hv
    have hw := (hexp' _ _ (hle _ _ _ (call_of_flat hpre pexp))).2.1
    rw [tabsW, word_winTab, loadHolds_mul_gen_pow, word_eOfNat]
    exact hw v (lt_of_lt_of_le hv (by decide))
  have hlist : ∀ {tab : E} {k : ℕ} {d0 d1 : E}, k < 9 →
      coreProgram.Rel rd fn_idx% «claim_list_digest» [tab, σ (.n k)] [d0, d1] →
      ClaimListOut rd tab (lg σ k) [d0, d1] := by
    intro tab k d0 d1 hk hrel
    obtain ⟨n, hn, hng, hout⟩ := hcld rd hm _ _ hrel
    rw [(hcl k hk).1] at hng
    have hn' : n < 136 * 2 ^ 32 := hn
    have hb := (hcl k hk).2
    rwa [gen_pow_inj (by omega) (by omega) hng]
  -- the public input's two cells
  have hpub : LoadHolds rd 1 0 (σ (.n (val% «main» "own_0"))) ∧ LoadHolds rd 1 1 (σ (.n (val% «main» "own_1"))) := by
    have l1 := load_sound ql1 atQ
    rw [const_sound qc1 atQ, word_one, assertEq_sound qe1 atQ] at l1
    have l2 := load_sound ql2 atQ
    rw [const_sound qc2 atQ, word_gen, assertEq_sound qe2 atQ] at l2
    refine ⟨l1, ?_⟩
    have l2' : LoadHolds rd (1 * gen ^ 1) 0 (σ (.n (val% «main» "own_1"))) := by rwa [one_mul, pow_one]
    have := (loadHolds_mul_gen_pow rd 1 1 0 _).mp l2'
    simpa using this
  -- the raw leanPCS statement's count, `1` or `g`, is an address: one of the public input's
  have haddr8 : ∃ t, LoadHolds rd (σ (.n (val% «main» "meta[8]"))) 0 t := by
    rw [l8]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (r8.trans_le he8) with h0 | h1
    · rw [h0, pow_zero]; exact ⟨_, hpub.1⟩
    · have h : LoadHolds rd (1 * gen ^ 1) 0 (σ (.n (val% «main» "own_1"))) :=
        (loadHolds_mul_gen_pow rd 1 1 0 _).mpr (by simpa using hpub.2)
      rw [h1]; exact ⟨_, by rwa [one_mul] at h⟩
  refine ⟨fun v hv => ?_, ⟨l9, by omega⟩, ⟨l10, by omega⟩, by omega, ⟨lM, by omega⟩, hlxs, hlss, hpcs, ⟨htot, by omega⟩, ?_, ?_, ?_,
    ?_, hlist (by omega) (hle _ _ _ (call_of_flat hpre pxl)),
    hlist (by omega) (hle _ _ _ (call_of_flat hpre psl)),
    hlist (by omega) (hle _ _ _ (call_of_flat hpre ppl)), hbytes,
    hlast (hsize (by omega) (by omega) pxz) (of_decide_eq_true pxl') pcx,
    hlast (hsize (by omega) (by omega) psz) (of_decide_eq_true psl') pcs,
    hlast (hsize (by omega) (by omega) ppz) (of_decide_eq_true ppl') pcp, hspm, hpcm, ?_, ?_, ?_,
    leanPcsPin_sound hC (by unfold ordG; omega) hpcs (fun hne => by simpa using guard_soundC plPin hpre hne),
    hown, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨lp, by omega, ?_⟩, ?_, ?_, ?_, ?_, ?_, hpub⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcl _ (by omega)
  · intro v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨_, touch_sound prcT atP⟩
      | exact ⟨_, touch_sound (prc _ (by omega)) atP⟩
      | exact haddr8
  · -- the exponent tables
    have := hle _ _ _ (call_of_flat hpre pexp)
    exact (hexp' _ _ this).1
  · have := hle _ _ _ (call_of_flat hpre pexp)
    exact (hexp' _ _ this).2.1
  · have := hle _ _ _ (call_of_flat hpre pexp)
    exact (hexp' _ _ this).2.2
  · -- raw leanXMSS
    exact loop_soundC (f := fn_idx% «main_loop3») (ps := rawXArgs σ) (N := σ (.n (val% «main» "meta[2]")))
      (B := fun x => C fn_idx% «main_loop3» (x :: rawXArgs σ) []) (by unfold ordG; omega) c2
      (fun x hx => rawX_stepC hX hx) (fun hne => by simpa [rawXArgs] using hguard3 hne)
  · -- raw leanSPHINCS
    exact loop_soundC (f := fn_idx% «main_loop4») (ps := rawSArgs σ) (N := σ (.n (val% «main» "meta[5]")))
      (B := fun x => C fn_idx% «main_loop4» (x :: rawSArgs σ) []) (by unfold ordG; omega) c5
      (fun x hx => rawS_stepC hS hx) (fun hne => by simpa [rawSArgs, ht4] using hguard4 hne)
  · -- raw leanPCS
    exact loop_soundC (f := fn_idx% «main_loop5»)
      (ps := [σ (.n (val% «main» "meta[8]")), σ (.n (val% «main» "pc_last_g")), σ (.n (val% «main» "pc_marks")), σ (.n (val% «main» "pc_table")), tabsW σ])
      (N := σ (.n (val% «main» "meta[8]"))) (by unfold ordG; omega) c8
      (fun x hx => ⟨(lp_stepC hC hm hx).1 _ _ _ _ _ rfl, (lp_stepC hC hm hx).2⟩)
      (fun hne => by simpa [ht5] using hguard5 hne)
  · -- the direct DA check
    intro hd1
    have hz : σ (.n (val% «main» "s63#1")) = 0 := by
      rw [add_sound pa63 atP, const_sound pc63 atP, word_gen, l10, hd1, pow_one, e_add_self]
    obtain ⟨hdall, -⟩ := holdsList_flat mDa dflat _ _ (hdz hz)
    have atD := atoms_of_flat hdall
    obtain ⟨-, -, h0, h1⟩ := mDa_digest atD
    have et : σ (.n (val% «main» "root_0~4")) = tabsW σ := by
      rw [isMul_sound dmt atD, const_sound dct atD]; rfl
    have hc := call_of_flat hdall dver
    rw [List.map_cons, List.map_nil, et] at hc
    exact ⟨hc, h0, h1⟩
  · -- no direct DA check: zeros
    intro hd0
    have hz : σ (.n (val% «main» "s63#1")) ≠ 0 := by
      rw [add_sound pa63 atP, const_sound pc63 atP, word_gen, l10, hd0, pow_zero, add_comm]
      exact gen_add_one_ne
    obtain ⟨hzall, -⟩ := holdsList_flat mDaZ zflat _ _ (hdn hz)
    have atZ := atoms_of_flat hzall
    have z0 := load_sound zl0 atZ
    have z1 := load_sound zl1 atZ
    rw [const_sound zc0 atZ, word_zero] at z0
    rw [const_sound zc1 atZ, word_zero] at z1
    exact ⟨z0, z1⟩
  · have := load_sound ml1 atM
    rwa [isMul_sound mmW atM, isMul_sound mm0 atM, hpcm, c8, lM, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      ← Nat.add_assoc] at this
  · rw [isMul_sound mgM atM, hpcm, c8, mul_assoc, ← pow_add]
  · -- `child_marks_g · MARK` is the mark after the merge's
    have hm1 : σ (.n (val% «main» "child_marks_g~1")) = markE := atM _ (of_decide_eq_true mcmc)
    have hm0 : σ (.n (val% «main» "child_marks_g~0")) =
        σ (.n (val% «main» "child_marks_g")) * σ (.n (val% «main» "child_marks_g~1")) :=
      atM _ (of_decide_eq_true mcmm)
    refine mul_right_cancel₀ (b := markE) (by decide) ?_
    rw [mul_comm (gen ^ _) markE, ← hm1, ← hm0, isMul_sound mcm0 atM, isMul_sound mgM atM, hpcm, c8, lM, hm1, mul_assoc, mul_assoc,
      ← pow_add, ← pow_add, ← Nat.add_assoc]
  · -- the merge
    have htm : σ (.n (val% «main» "merge_tabs")) = tabsW σ := by
      rw [isMul_sound mtm atM, const_sound mtc atM]; rfl
    exact loop_soundC (f := fn_idx% «main_loop9»)
      (ps := [σ (.n (val% «main» "n_merge")), σ (.n (val% «main» "pc_last_g")), σ (.n (val% «main» "merge_marks")),
        σ (.n (val% «main» "child_marks_g")), σ (.n (val% «main» "pc_table")), tabsW σ])
      (N := σ (.n (val% «main» "n_merge"))) (by unfold ordG; omega) lM
      (fun x hx => ⟨(mg_stepC hC hm hx).1 _ _ _ _ _ _ rfl, (mg_stepC hC hm hx).2⟩)
      (fun hne => by simpa [htm] using guard_soundC ml9 hpm hne)
  · -- the children: each one's statement from `main_loop7`, its proof's check from `main_loop8`
    have hdig := loop_soundC (f := fn_idx% «main_loop7»)
      (ps := [σ (.n (val% «main» "n_children")), σ (.n (val% «main» "written")), σ (.n (val% «main» "lx_table")), σ (.n (val% «main» "lx_slots_g")), σ (.n (val% «main» "lean_sphincs_table")), σ (.n (val% «main» "lean_sphincs_slots_g")), σ (.n (val% «main» "pc_table")), σ (.n (val% «main» "pc_slots_g")), σ (.n (val% «main» "child_carried")), σ (.n (val% «main» "da_digests")), σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "child_pi"))])
      (N := σ (.n (val% «main» "n_children"))) (by unfold ordG; omega) l9
      (fun x hx => ⟨(kidSt_stepC hC hle hm hx).1 _ _ _ _ _ _ _ _ _ _ _ _ _ rfl,
        (kidSt_stepC hC hle hm hx).2⟩)
      (fun hne => by simpa using guard_soundC ml5 hpm hne)
    have hsub := loop_soundC (f := fn_idx% «main_loop8»)
      (ps := [σ (.n (val% «main» "n_children")), σ (.n (val% «main» "child_pi")), σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "g_squares")), σ (.n (val% «main» "child_fresh"))])
      (N := σ (.n (val% «main» "n_children"))) (by unfold ordG; omega) l9
      (fun x hx => ⟨(kidPf_stepC hC hx).1 _ _ _ _ _ _ rfl, (kidPf_stepC hC hx).2⟩)
      (fun hne => by simpa using guard_soundC ml6 hpm hne)
    intro c hc
    obtain ⟨p0, p1, hd⟩ := hdig c hc
    obtain ⟨q0, q1, hs⟩ := hsub c hc
    exact hd.step hs
  · have := load_sound mlN atM
    have hc : σ (.n (val% «main» "s70#2")) = markE := atM _ (of_decide_eq_true mcm)
    rw [isMul_sound mmN atM, l9, assertEq_sound meq atM, isMul_sound mmt atM, hc] at this
    have := (loadHolds_mul_gen_pow rd _ (lg σ 10) 0 _).mp this
    simpa using this
  · -- with a direct DA check, the node's own slot
    intro hd1
    have hz : σ (.n (val% «main» "s74#3")) = 0 := by
      rw [assertEq_sound mae atM, const_sound mc0 atM, word_zero]
    rw [isMul_sound mmz atM, add_sound map atM, add_sound mad atM, const_sound mc1 atM,
      word_one, l10, hd1, pow_one] at hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · rw [hp, l9] at h0
      exact gen_pow_inj' (by omega) (by omega) (e_add_eq_zero_iff.mp h0) |>.trans rfl |>.symm.trans
        (by rw [rp]) |>.symm
    · exact absurd h0 gen_add_one_ne
  · rw [isMul_sound mmd atM, isMul_sound mmd0 atM, lp, ← pow_add, two_mul]
  · intro hk0 k hk
    have hz : σ (.n (val% «main» "s77#1")) = 0 := by
      rw [add_sound mal atM, const_sound mcl atM, word_one, l9, hk0, pow_zero, e_add_self]
    obtain ⟨hlall, -⟩ := holdsList_flat mLeaf (List.all_eq_true.mpr lflat) _ _ (hlz hz)
    have atL := atoms_of_flat hlall
    obtain ⟨hz, hl⟩ := lzero k hk
    have := load_sound hl atL
    rwa [const_sound hz atL, word_zero] at this
  · intro hk0
    have hz : σ (.n (val% «main» "s77#1")) ≠ 0 := by
      rw [add_sound mal atM, const_sound mcl atM, word_one, l9]
      intro he
      have h2 : gen ^ 0 = gen ^ lg σ 10 := (pow_zero gen).trans (e_add_eq_zero_iff.mp he).symm
      exact hk0 (gen_pow_inj' (by omega) (by omega) h2).symm
    obtain ⟨haall, -⟩ := holdsList_flat mAgg (List.all_eq_true.mpr aflat) _ _ (hln hz)
    exact call_of_flat haall acall
  · exact ⟨load_sound qld0 atQ, load_sound qld1 atQ⟩
  · exact hle _ _ _ (call_of_flat hpost qsd)

end
end LeanVM.Guest.B1.Main
