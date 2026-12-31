/-
  LeanVM.Guest.B1.Tables.VtC.APreLoads

  `verify_tables`' prefix loads read what it reads (`VtHonest.linP`).
-/

module

public import LeanVM.Guest.B1.Tables.VtC.APSec
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.Tables.VtC.InBuf
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The prefix's loads

`vtEvA_load`: a load of `vtEvA` is a statement of `vtPreA` (no `ite` branch loads). `vtP_loadsB`: the loads of
statements `block_index_mle ..< x@6` go through `vtBufsBIdx`'s pointers below their lengths (the kernel). `vt_prefix_loads`:
on a memory defined below `2^κ` holding `linP` and an oracle agreeing with `vtWb` below `x@6`, every load of
`vtEvA` reads inside `linP`: statements `0 ..< block_index_mle` by `vtS_loads`, the others by `vtP_loadsB`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

theorem loadsInBuf_mono {σ : Val} {b1 b2 : List (E × ℕ)} {blk : List Stmt}
    (hsub : ∀ q ∈ b1, ∃ q' ∈ b2, q'.1 = q.1 ∧ q.2 ≤ q'.2) (h : LoadsInBuf σ b1 blk) :
    LoadsInBuf σ b2 blk := by
  intro d p off hm
  obtain ⟨q, hq, j, hp, hj⟩ := h d p off hm
  obtain ⟨q', hq', e1, e2⟩ := hsub q hq
  exact ⟨q', hq', j, by rw [e1]; exact hp, by omega⟩

/-- A load of a flattened list without loads in `ite` branches is one of the list's statements. -/
theorem flatIte_load : ∀ {pre : List Stmt}, pre.all noLoadIte = true → ∀ {d p : V} {off : ℕ},
    Stmt.atom (.load d p off) ∈ (flatIte pre).map fixNe → Stmt.atom (.load d p off) ∈ pre
  | [], _, _, _, _, h => by simp [flatIte] at h
  | s :: pre, hn, d, p, off, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    have et : t = .atom (.load d p off) := by
      cases t with
      | atom a => cases a <;> simp_all [fixNe]
      | _ => simp_all [fixNe]
    subst et
    cases s with
    | ite c z n =>
      simp only [flatIte, List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · have := List.all_eq_true.mp hn.1 _ (List.mem_append_left _ ht); simp at this
      · have := List.all_eq_true.mp hn.1 _ (List.mem_append_right _ ht); simp at this
      · exact List.mem_cons_of_mem _ (flatIte_load hn.2 (List.mem_map_of_mem ht))
    | _ =>
      simp only [flatIte, List.mem_cons] at ht
      rcases ht with ht | ht
      · rw [ht]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (flatIte_load hn.2 (List.mem_map_of_mem ht))

theorem vtEvA_load {d p : V} {off : ℕ} (h : Stmt.atom (.load d p off) ∈ vtEvA) :
    Stmt.atom (.load d p off) ∈ (vtPre.drop 0).take (pos% «verify_tables» "x@6") := by
  have hn : vtPreA.all noLoadIte = true := by
    rw [vtPreA]
    exact List.all_eq_true.mpr fun s hs ↦ List.all_eq_true.mp vt_noLoadIte s (List.mem_of_mem_take hs)
  rw [List.drop_zero]
  exact flatIte_load hn h

theorem vtP_loads_checkB :
    ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
      (span% «verify_tables» "block_index_mle" "x@6")).all
      (fun s ↦ match s with
        | .atom (.load _ p off) => vtBufsBIdx.any fun q ↦ decide (p = .n q.1) && decide (off < q.2)
        | _ => true) = true := by simp only [vtPre_drop]; decide +kernel

/-- **The loads of statements `block_index_mle ..< x@6` go through `vtBufsBIdx`.** -/
theorem vtP_loadsB (σ : Val) :
    LoadsInBuf σ (vtBufsB σ) ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
      (span% «verify_tables» "block_index_mle" "x@6")) := by
  intro d p off hm
  have := List.all_eq_true.mp vtP_loads_checkB _ hm
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨q, hq, rfl, hoff⟩ := this
  exact vt_inBuf_direct (List.mem_map.mpr ⟨q, hq, rfl⟩) hoff

/-- A buffer read of a layout's run: the address inside the layout. -/
theorem inBuf_regionL {σ : Val} {L : Main.Layout} {p : V} {off : ℕ}
    (h : InBuf σ (L.map fun q ↦ (ptr q.1, q.2.length)) p off) :
    ∃ i, (σ p).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL L i := by
  obtain ⟨q, hq, j, hp, hj⟩ := h
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  refine ⟨q'.1 + j + off, by rw [hp]; exact VerifySub.ptr_mul_gen_limb _ _ _, q', hq', by omega, ?_⟩
  simp only at hj
  omega

set_option maxRecDepth 100000 in
/-- **The prefix's loads read what it reads.** -/
theorem vt_prefix_loads (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) {κ : ℕ} (hκ : 14 ≤ κ)
    (h : H.Ok) (hs : VtShape H) (S₀ : KeccakState) (fp : ℕ) {rd : Reader} {w : ℕ → E} (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    ∀ d p off, Stmt.atom (.load d p off) ∈ vtEvA → ∃ i,
      (vtσ rd w (H.args B) p).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL (H.linP B fs S₀ fp) i := by
  have hl : (H.args B).length = 16 := rfl
  set bufs : List (E × ℕ) := (H.linP B fs S₀ fp).map fun q ↦ (ptr q.1, q.2.length) with hbufs
  have mem : ∀ q ∈ H.linP B fs S₀ fp, ∀ n ≤ q.2.length, ∃ q' ∈ bufs, q'.1 = ptr q.1 ∧ n ≤ q'.2 :=
    fun q hq n hn ↦ ⟨_, List.mem_map_of_mem hq, rfl, hn⟩
  have lin : ∀ q ∈ (H.linL B).tail, q ∈ H.linP B fs S₀ fp := fun q hq ↦
    List.mem_append_left _ (vt_linL_mem hq)
  have p : ∀ i < 16, vtσ rd w (H.args B) (.n i) = (H.args B).getD i 0 := fun i hi ↦ vt_param hl hi
  obtain ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hfitP, hfitC, hbc⟩ := hs
  have hx5 := h.hx5
  -- the allocations through the oracle
  have own : ∀ {j v n : ℕ}, j < lit% vtOwnZ → vtAllocVars.getD j 0 = v → n ≤ (H.ownW0 B j).length →
      ∃ q' ∈ bufs, q'.1 = w v ∧ n ≤ q'.2 := fun {j v n} hj hv hn ↦ by
    rw [← hv, hw _ (vtAllocVars_lt j hj), vtWb_alloc H cert fs fp (by omega)]
    exact mem _ (vt_linP_ownMem (by omega) (by omega)) n hn
  obtain ⟨a03, -, -, a17, -, -, -⟩ := vtAllocVars_at
  have aσ : ∀ j < 4, vtσ rd w (H.args B) (.n
      ((val% «verify_tables» "group_key") + j)) = w ((val% «verify_tables» "group_key") + j) := by
    intro j hj
    interval_cases j
    · exact vt_allocAt hl 8 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 9 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 10 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 11 (k := 26) (by decide +kernel)
  have a26 : vtσ rd w (H.args B) (.n ((val% «verify_tables» "group_key") + 0)) =
      w ((val% «verify_tables» "group_key") + 0) := aσ 0 (by norm_num)
  have a27 : vtσ rd w (H.args B) (.n ((val% «verify_tables» "group_key") + 1)) =
      w ((val% «verify_tables» "group_key") + 1) := aσ 1 (by norm_num)
  have a28 : vtσ rd w (H.args B) (.n ((val% «verify_tables» "group_key") + 2)) =
      w ((val% «verify_tables» "group_key") + 2) := aσ 2 (by norm_num)
  have a29 : vtσ rd w (H.args B) (.n ((val% «verify_tables» "group_key") + 3)) =
      w ((val% «verify_tables» "group_key") + 3) := aσ 3 (by norm_num)
  have ownG : ∀ j < 4, (H.ownW0 B j).length = 26 := by
    intro j hj
    rw [VtHonest.ownW0_head H B hj]
    interval_cases j <;> simp [vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW]
  -- statements `0 ..< block_index_mle`
  obtain ⟨sV, -⟩ := vtP_secS H B cert fs S₀ fp hκ ⟨hlm, hlmμ, h19, hμ33, hr, hτ31, hτμ, hwl, hll, hfitP, hfitC, hbc⟩
    hlow hm hw
  have hτ33 : ∀ t < 6, H.τ t < 33 := fun t ht ↦ Nat.lt_trans (hτ31 t ht) (by norm_num)
  have hdims : ReadsAt rd (vtσ rd w (H.args B) (.n (val% «verify_tables» "dims_g"))) (gen ^ H.lm :: (vtTauList H.τ).map
      (gen ^ ·)) := by
    rw [p 6 (by norm_num)]
    exact hm _ (lin (B.dims, H.dimsW) (by simp [VtHonest.linL]))
  have hord : ReadsAt rd (vtσ rd w (H.args B) (.n (val% «verify_tables» "group_order"))) (vtGOrdW H.lm H.τ) := by
    rw [show val% «verify_tables» "group_order" = (val% «verify_tables» "group_key") + 3 from rfl, aσ 3 (by norm_num)]
    have := vt_ownRead H B cert fs S₀ fp (rd := rd) hm hw (j := 3) (by norm_num) (a03 3 (by norm_num))
    rwa [VtHonest.ownW0_head H B (j := 3) (by norm_num)] at this
  have LS := loadsInBuf_mono (b2 := bufs) (fun q hq ↦ ?_)
    (vtS_loads (rd := rd) (w := w) (args := H.args B) sV (fun q hq ↦ List.mem_map_of_mem hq) hlm hτ33 hdims hord)
  rotate_left
  · simp only [vtBufsSIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.dims, H.dimsW) (by simp [VtHonest.linL])) 7
        (by simp [VtHonest.dimsW, vtTauList, nTables])
      exact ⟨q', h1, by rw [h2, p 6 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.rows, H.rows.map eOfNat) (by simp [VtHonest.linL])) 6
        (by simp [hr])
      exact ⟨q', h1, by rw [h2, p 7 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.sq, expTableWordsW) (by simp [VtHonest.linL])) 238
        (by rw [length_expTableWordsW]; decide)
      exact ⟨q', h1, by rw [h2, p 8 (by norm_num)]; rfl, h3⟩
    all_goals first
      | (obtain ⟨q', h1, h2, h3⟩ := own (j := 0) (n := 26) (by norm_num) (a03 0 (by norm_num)) (ownG 0 (by norm_num)).ge
         exact ⟨q', h1, by rw [h2, a26], h3⟩)
      | (obtain ⟨q', h1, h2, h3⟩ := own (j := 1) (n := 26) (by norm_num) (a03 1 (by norm_num)) (ownG 1 (by norm_num)).ge
         exact ⟨q', h1, by rw [h2, a27], h3⟩)
      | (obtain ⟨q', h1, h2, h3⟩ := own (j := 2) (n := 26) (by norm_num) (a03 2 (by norm_num)) (ownG 2 (by norm_num)).ge
         exact ⟨q', h1, by rw [h2, a28], h3⟩)
      | (obtain ⟨q', h1, h2, h3⟩ := own (j := 3) (n := 26) (by norm_num) (a03 3 (by norm_num)) (ownG 3 (by norm_num)).ge
         exact ⟨q', h1, by rw [h2, a29], h3⟩)
  -- statements `block_index_mle ..< x@6`
  have e787 : vtσ rd w (H.args B) (.n
      (val% «verify_tables» "block_index_mle")) = w (val% «verify_tables» "block_index_mle") :=
    vt_allocAt hl (pos% «verify_tables» "block_index_mle") (k := lit% nBlocks) (by decide +kernel)
  have LB := loadsInBuf_mono (b2 := bufs) (fun q hq ↦ ?_) (vtP_loadsB (vtσ rd w (H.args B)))
  rotate_left
  · simp only [vtBufsB, vtBufsBIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (List.mem_append_left _ (List.mem_cons_self (a := (B.fsE, cellsList S₀))))
        13 (by simp [cellsList])
      exact ⟨q', h1, by rw [h2, p 0 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.cur, H.curW) (by simp [VtHonest.linL])) 6
        (by simp only [VtHonest.curW, VtHonest.words, List.length_append, hx5, List.length_singleton]; omega)
      exact ⟨q', h1, by rw [h2, p 1 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.fpw, H.weights) (by simp [VtHonest.linL])) 16 (by simp only; omega)
      exact ⟨q', h1, by rw [h2, p 9 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.pool, H.poolW) (by simp [VtHonest.linL])) 5
        (by simp [VtHonest.poolW, hx5])
      exact ⟨q', h1, by rw [h2, p 11 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := own (j := 17) (n := lit% nBlocks) (by norm_num) a17
        (by rw [VtHonest.ownW0_mid H B (k := 1) (by norm_num)]; simp [vtIdxBufW])
      exact ⟨q', h1, by rw [h2, e787], h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.leaves, H.values) (by simp [VtHonest.linL])) 3 (by simp only; omega)
      exact ⟨q', h1, by rw [h2, p 14 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (lin (B.zeta, H.point) (by simp [VtHonest.linL])) 1 (by simp only; omega)
      exact ⟨q', h1, by rw [h2, p 4 (by norm_num)]; rfl, h3⟩
  intro d p' off hld
  have hall := forall_slice_join (a := 0) (l1 := (pos% «verify_tables» "block_index_mle")) (l2 := (span% «verify_tables» "block_index_mle" "x@6"))
    (P := fun s ↦ ∀ d p' off, s = .atom (.load d p' off) → InBuf (vtσ rd w (H.args B)) bufs p' off)
    (fun s hs d p' off e ↦ LS d p' off (e ▸ hs)) (fun s hs d p' off e ↦ LB d p' off (e ▸ hs))
  exact inBuf_regionL (hall _ (vtEvA_load hld) d p' off rfl)

end
end LeanVM.Guest.B1.Tables
