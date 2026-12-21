/-
  LeanVM.Guest.B1.Tables.VtC.ABL

  `verify_tables`' loads on a memory holding its words, at the oracle's valuation: each reads the
  caller's buffers, the frame runs, the own buffers or the returned runs.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ABF
import LeanVM.Guest.B1.Tables.VtC.APreLoads
import LeanVM.Guest.B1.Tables.VtC.BAll
import LeanVM.Guest.B1.Tables.VtC.ZInBuf
import LeanVM.Guest.B1.Tables.VtC.InBuf
import LeanVM.Guest.B1.KeccakGkr.LoopRuns
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Core.StmtsAppend
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The loads

`BufWin`: a pointer starting a run of words inside a buffer. `vtF_loadsInBuf`: the window's loads
(`x@10 ..< vtLastAt`) read `fp_w`, the evaluations at the cursor, the table sumcheck's sponge pointer's
cells `8 .. 12`, and the running products and the equality prefix at each table's height.

`vtAB_loads`: on a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation, every load
reads the caller's buffers, the frame runs, the own buffers or the returned runs: statements `0 ..< block_index_mle`
by `vt_prefix_loads`, the bus sides by `vtB_loadsInBuf`, the table sumcheck's setup by `vtZ_inBuf`, the
window by `vtF_loadsInBuf`, the public input's binding by `vtZt_inBuf`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut cellsList_length)

@[expose] public section

/-- The pointer `σ p` starts a run of `len` words inside one of the buffers. -/
def BufWin (σ : Val) (bufs : List (E × ℕ)) (p : V) (len : ℕ) : Prop :=
  ∃ q ∈ bufs, ∃ j : ℕ, σ p = q.1 * gen ^ j ∧ j + len ≤ q.2

theorem BufWin.inBuf {σ : Val} {bufs : List (E × ℕ)} {p : V} {len : ℕ}
    (h : BufWin σ bufs p len) {off : ℕ} (ho : off < len) : InBuf σ bufs p off := by
  obtain ⟨q, hq, j, e, hj⟩ := h
  exact ⟨q, hq, j, e, by omega⟩

/-- A run at `σ p'·g^m`, `m + 1` inside a run at `σ p'`. -/
theorem BufWin.shift {σ : Val} {bufs : List (E × ℕ)} {p p' : V} {len m : ℕ}
    (h : BufWin σ bufs p' len) (hm : m < len) (e : σ p = σ p' * gen ^ m) : InBuf σ bufs p 0 := by
  obtain ⟨q, hq, j, e', hj⟩ := h
  exact ⟨q, hq, j + m, by rw [e, e', mul_assoc, ← pow_add], by omega⟩

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **The window's loads land in buffers.** -/
theorem vtF_loadsInBuf (hl : args.length = 17) {bufs : List (E × ℕ)}
    (hW : BufWin σv bufs (.n (val% «verify_tables» "fp_w")) 16)
    (hcur : BufWin σv bufs (.n (val% «verify_tables» "cursor@5")) vtNEv)
    {τs : ℕ → ℕ} (hkbt : ∀ t < 6, σv (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τs t)
    {n : ℕ} (hgn : σv (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) (hτn : ∀ t < 6, τs t ≤ n)
    (hcp : BufWin σv bufs (.n (val% «verify_tables» "zc_cprod")) (n + 1))
    (hpe : BufWin σv bufs (.n (val% «verify_tables» "zc_peq")) (n + 1))
    (hsp : BufWin σv bufs (.n vtSp) 13) :
    LoadsInBuf σv bufs ((vtPre.drop vtFLo).take (vtLastAt - vtFLo)) := by
  intro d p off hs
  rw [stmtsEqb_sound vtF_split] at hs
  rcases List.mem_append.mp hs with hs | hs
  swap
  · simp at hs
  cases hr : rdFpw (.atom (.load d p off))
  · have hf : Stmt.atom (.load d p off) ∈ vtFTags.flatMap vtFTagT := by
      rw [← stmtsEqb_sound vtF_cover]
      exact List.mem_filter.mpr ⟨hs, by simp [hr, autoB, Fwd.pureB, hintB]⟩
    obtain ⟨q, hq, hsq⟩ := List.mem_flatMap.mp hf
    rcases vtFTags_spec q hq with ⟨h0, hk⟩ | ⟨h1, -⟩ | rfl | ⟨h3, ht⟩
    · obtain ⟨a, k⟩ := q
      simp only at h0 hk
      subst h0
      simp only [vtFTagT, vtEvRest, List.mem_cons, List.not_mem_nil, or_false,
        Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq] at hsq
      obtain ⟨-, rfl, rfl⟩ := hsq
      exact hcur.inBuf hk
    · obtain ⟨a, j⟩ := q
      simp only at h1
      subst h1
      simp [vtFTagT, vtPermT, permA] at hsq
    · simp only [vtFTagT, vtCapT, stLoadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
        Atom.load.injEq] at hsq
      rcases hsq with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        exact hsp.inBuf (by norm_num)
    · obtain ⟨a, t⟩ := q
      simp only at h3 ht
      subst h3
      obtain ⟨e1, e3⟩ := vtF_airVals (w := w) hl hkbt hgn hτn ht
      have hfilt := stmtsEqb_sound (vtAirT_rest t ht)
      simp only [vtFTagT] at hsq
      rw [hfilt] at hsq
      simp only [vtAirRest, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
        Atom.load.injEq, reduceCtorEq, false_or] at hsq
      rcases hsq with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact hcp.shift (by omega) e1
      · exact hpe.shift (by have := hτn t ht; omega) e3
  · obtain ⟨d', off', e⟩ := rdFpw_load hr
    simp only [Stmt.atom.injEq, Atom.load.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hm : Stmt.atom (.load d (.n (val% «verify_tables» "fp_w")) off) ∈ vtEvL :=
      vtEvL_mem (vtF_mem hs) (fun _ _ _ h ↦ by cases h)
    have := List.all_eq_true.mp vtF_loadsBelow _ hm
    simp only at this
    have := List.all_eq_true.mp this (val% «verify_tables» "fp_w", 16) (by simp)
    exact hW.inBuf (by simpa using this)

end

theorem vtPre_length_le : vtPre.length ≤ vtZtHi := by
  rw [← List.drop_eq_nil_iff, vtPre_drop]
  exact List.eq_nil_of_length_eq_zero (by decide +kernel)

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

/-- What the prefix reads is the caller's buffers or the own buffers. -/
theorem vt_linP_cases {q : ℕ × List E} (hq : q ∈ H.linP B fs S₀ fp) :
    q ∈ H.linLAt B S₀ ∨ q ∈ bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl hq
  · right
    obtain ⟨i, hi, e⟩ := List.mem_eraseIdx_iff_getElem?.mp hq
    rw [bufL, List.getElem?_zip_eq_some] at e
    obtain ⟨e1, e2⟩ := e
    have hil : i < 130 := by
      have := (List.getElem?_eq_some_iff.mp e2).1
      rwa [H.ownW_length] at this
    have e2' : q.2 = (H.ownF B cert fs fp fps).getD i [] := by
      rw [VtHonest.ownF, H.ownW_getD_ne B _ (fun _ ↦ 0) hi, List.getD_eq_getElem?_getD, e2]; rfl
    have e1' : q.1 = H.ownJ fs fp i := by
      rw [VtHonest.ownJ, VtHonest.ownAt, List.getD_eq_getElem?_getD, e1]; rfl
    rw [show q = (H.ownJ fs fp i, (H.ownF B cert fs fp fps).getD i []) from Prod.ext e1' e2']
    exact vt_ownF_mem hil

set_option maxRecDepth 100000 in
/-- **`verify_tables`' loads read its words**: the caller's buffers, the frame runs, the own buffers or
the returned runs. -/
theorem vtAB_loads (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ q ∈ vtPre.filterMap Stmt.loadS, ∃ i,
      (σh q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (H.linLAt B S₀) i ∨ RegionL (vtLret cert H.S' fp ++ vtLfr cert (H.bcR 1).1.state H.Sz fp) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) i ∨
          RegionL (H.outsL B cert fs fps) i) := by
  have hl : (H.args B).length = 17 := rfl
  have hw : ∀ i < (val% «verify_tables» "bfs0@1"), vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  have p : ∀ i < (val% «verify_tables» "kb[0]"), σh (.n i) = (H.args B).getD i 0 := fun i hi ↦ vtAB_param hi
  have hx5 := h.hx5
  have hbcW := h.hbcW
  have hwl := hs.hwl
  have hll := hs.hll
  -- the layouts
  let LF := vtLret cert H.S' fp ++ vtLfr cert (H.bcR 1).1.state H.Sz fp
  let LO := bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)
  let LX : Main.Layout := H.linP B fs S₀ fp ++ LF ++ LO ++ H.outsL B cert fs fps
  let bufs : List (E × ℕ) := LX.map fun q ↦ (ptr q.1, q.2.length)
  let R : ℕ → Prop := fun i ↦ RegionL (H.linLAt B S₀) i ∨ RegionL LF i ∨ RegionL LO i ∨
    RegionL (H.outsL B cert fs fps) i
  have mP : ∀ q ∈ H.linP B fs S₀ fp, q ∈ LX := fun q hq ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))
  have mF : ∀ q ∈ LF, q ∈ LX := fun q hq ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
  have mO : ∀ q ∈ LO, q ∈ LX := fun q hq ↦ List.mem_append_left _ (List.mem_append_right _ hq)
  have mU : ∀ q ∈ H.outsL B cert fs fps, q ∈ LX := fun q hq ↦ List.mem_append_right _ hq
  have mL : ∀ q ∈ (H.linL B).tail, q ∈ LX := fun q hq ↦ mP q (List.mem_append_left _ (vt_linL_mem hq))
  have linPR : ∀ i, RegionL (H.linP B fs S₀ fp) i → R i := by
    rintro i ⟨q, hq, h1, h2⟩
    rcases vt_linP_cases (cert := cert) (fps := fps) hq with hq | hq
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨q, hq, h1, h2⟩))
  have reg : ∀ i, RegionL LX i → R i := by
    rintro i ⟨q, hq, h1, h2⟩
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact linPR i ⟨q, hq, h1, h2⟩
        · exact Or.inr (Or.inl ⟨q, hq, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q, hq, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q, hq, h1, h2⟩))
  have mem : ∀ q ∈ LX, ∀ n ≤ q.2.length, ∃ q' ∈ bufs, q'.1 = ptr q.1 ∧ n ≤ q'.2 :=
    fun q hq n hn ↦ ⟨_, List.mem_map_of_mem hq, rfl, hn⟩
  have win : ∀ q ∈ LX, ∀ (p : V) (j len : ℕ), σh p = ptr q.1 * gen ^ j → j + len ≤ q.2.length →
      BufWin σh bufs p len :=
    fun q hq _ j _ e hj ↦ ⟨_, List.mem_map_of_mem hq, j, e, hj⟩
  -- what each slice gives
  let P : Stmt → Prop := fun s ↦ ∀ d p off, s = .atom (.load d p off) →
    ∃ i, (σh p).limb 0 * addressOfIndex off = addressOfIndex i ∧ R i
  have ofBuf : ∀ {blk : List Stmt}, LoadsInBuf σh bufs blk → ∀ s ∈ blk, P s := fun hb s hs d p off e ↦ by
    obtain ⟨i, hi, hr⟩ := inBuf_regionL (L := LX) (hb d p off (e ▸ hs))
    exact ⟨i, hi, reg i hr⟩
  -- statements `0 ..< block_index_mle`
  have P1 : ∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "block_index_mle"), P s := by
    intro s hm d p off e
    subst e
    rw [List.drop_zero] at hm
    have hmA : Stmt.atom (.load d p off) ∈ vtPreA :=
      List.mem_of_mem_take (l := vtPre.take (pos% «verify_tables» "bfs0@1"))
        (show _ ∈ (vtPre.take (pos% «verify_tables» "bfs0@1")).take (pos% «verify_tables» "block_index_mle") by rwa [List.take_take,
        show min (pos% «verify_tables» "block_index_mle") (pos% «verify_tables» "bfs0@1") = (pos% «verify_tables» "block_index_mle") from rfl])
    have hA : Stmt.atom (.load d p off) ∈ vtEvA := by
      unfold vtEvA
      exact List.mem_map_of_mem (f := fixNe) (mem_flatIte_of (fun _ _ _ h ↦ by cases h) hmA)
    obtain ⟨i, hi, hr⟩ := vt_prefix_loads H B cert fs le_rfl h hs S₀ fp M.low M.linP hw d p off hA
    exact ⟨i, hi, linPR i hr⟩
  -- statements `block_index_mle ..< g_zc_n`
  obtain ⟨-, -, -, -, e1659, -⟩ := vtAB_shareVals h hs hS₀ M
  have own : ∀ {j v n : ℕ}, j < 126 → vtAllocVars.getD j 0 = v → n ≤ (H.ownW0 B j).length →
      ∃ q' ∈ bufs, q'.1 = vtWo H B cert fs fp fps v ∧ n ≤ q'.2 := fun {j v n} hj hv hn ↦ by
    rw [← hv, hw _ (vtAllocVars_lt j hj), vtWo_alloc H cert fs fp (by omega)]
    exact mem _ (mP _ (vt_linP_ownMem (by omega) (by omega))) n hn
  obtain ⟨-, -, -, a17, -, -, -⟩ := vtAllocVars_at
  have e787 : σh (.n (val% «verify_tables» "block_index_mle")) =
      vtWo H B cert fs fp fps (val% «verify_tables» "block_index_mle") :=
    vt_allocAt hl (pos% «verify_tables» "block_index_mle") (k := 167) (by decide +kernel)
  have LB := loadsInBuf_mono (b2 := bufs) (fun q hq ↦ ?_)
    (vtB_loadsInBuf σh (by rw [e1659, p 1 (by norm_num)]; rfl))
  rotate_left
  · simp only [vtBufsB, vtBufsBIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mP _ (List.mem_append_left _ (List.mem_cons_self (a := (B.fsE, cellsList S₀)))))
        13 (by simp [cellsList])
      exact ⟨q', h1, by rw [h2, p 0 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.cur, H.curW) (by simp [VtHonest.linL])) 15
        (by simp only [VtHonest.curW, VtHonest.words, List.length_append, hx5, hbcW]; omega)
      exact ⟨q', h1, by rw [h2, p 1 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.fpw, H.weights) (by simp [VtHonest.linL])) 16 (by simp only; omega)
      exact ⟨q', h1, by rw [h2, p 9 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.pool, H.poolW) (by simp [VtHonest.linL])) 5
        (by simp [VtHonest.poolW, hx5])
      exact ⟨q', h1, by rw [h2, p 11 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := own (j := 17) (n := 167) (by norm_num) a17
        (by rw [VtHonest.ownW0_mid H B (k := 1) (by norm_num)]; simp [vtIdxBufW])
      exact ⟨q', h1, by rw [h2, e787], h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.leaves, H.values) (by simp [VtHonest.linL])) 3 (by simp only; omega)
      exact ⟨q', h1, by rw [h2, p 14 (by norm_num)]; rfl, h3⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.bcp, H.slots) (by simp [VtHonest.linL])) 4
        (by simp [VtHonest.slots, bcSlots, busBits])
      exact ⟨q', h1, by rw [h2, p 15 (by norm_num)]; rfl, h3⟩
  -- statements `vtZLo ..< vtZHi`
  obtain ⟨-, Z⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨z77, -, -, -, -, -, -, z66, z67, -⟩ := Z
  obtain ⟨e53, e54, -, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  have ownBuf : ∀ k < 4, (ptr (H.ownJ fs fp (126 + k)), [105, 35, 34, 35].getD k 0) ∈ bufs := by
    intro k hk
    have e : ((H.ownF B cert fs fp fps).getD (126 + k) []).length = [105, 35, 34, 35].getD k 0 := by
      rw [VtHonest.ownF, H.ownW_getD_Z B _ hk]
      interval_cases k <;> simp [zcRoundsW_len, zcCprodW, zcRkW] <;> omega
    rw [← e]
    exact List.mem_map_of_mem (mO _ (vt_ownF_mem (by omega)))
  obtain ⟨t0, -, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  have e1606 : σh (.n (val% «verify_tables» "bfs0@3")) = ptr (fps.getD (123 + 2) 0 + cert fn_idx% «plain_round» (.n
      (val% «verify_tables» "s12.u0.s1.u0.s3#0"))) := t0
  have mOut2 : (fps.getD (123 + 2) 0 + cert fn_idx% «plain_round» (.n (val% «verify_tables» "s12.u0.s1.u0.s3#0")),
      cellsList ((H.kidsIn0 B fs).tailSq 2).2.state) ∈ H.outsL B cert fs fps :=
    List.mem_append_left _ (List.mem_map.mpr ⟨2, List.mem_range.mpr (by norm_num), rfl⟩)
  have LZ := loadsInBuf_mono (b2 := bufs) (fun q hq ↦ ?_)
    (vtZ_inBuf (rd := rd) (w := vtWo H B cert fs fp fps) hl (n := H.n) z77 (by omega)
      (bufs := [(σh (.n (val% «verify_tables» "zc_rounds")), 105), (σh (.n (val% «verify_tables» "zc_cprod")), 35),
      (σh (.n (val% «verify_tables» "bfs0@3")), 13)]) (by simp) (by simp) (by simp))
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, ownBuf 0 (by norm_num), by rw [e53], le_rfl⟩
    · exact ⟨_, ownBuf 1 (by norm_num), by rw [e54], le_rfl⟩
    · obtain ⟨q', h1, h2, h3⟩ := mem _ (mU _ mOut2) 13 (by rw [cellsList_length])
      exact ⟨q', h1, by rw [h2, e1606], h3⟩
  -- statements `x@10 ..< vtLastAt`
  obtain ⟨-, skb, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  have hkbt : ∀ t < 6, σh (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := by
    intro t ht
    have := skb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega] at this
    rw [this, show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  have hW : BufWin σh bufs (.n (val% «verify_tables» "fp_w")) 16 :=
    win (B.fpw, H.weights) (mL _ (by simp [VtHonest.linL])) _ 0 16
      (by rw [p 9 (by norm_num), pow_zero, mul_one]; rfl) (by simp only; omega)
  have hcur : BufWin σh bufs (.n (val% «verify_tables» "cursor@5")) vtNEv :=
    win (B.cur, H.curW) (mL _ (by simp [VtHonest.linL])) _ (15 + 3 * H.n) vtNEv
      (by rw [z67, e1659]; dsimp only; ring)
      (by simp only [VtHonest.curW, VtHonest.words, List.length_append, hx5, hbcW, h.hxR,
            vtAB_sentW_length h hs.hr]; omega)
  have hcp : BufWin σh bufs (.n (val% «verify_tables» "zc_cprod")) (H.n + 1) :=
    ⟨_, ownBuf 1 (by norm_num), 0, by rw [e54, pow_zero, mul_one], by simp; omega⟩
  have hpe : BufWin σh bufs (.n (val% «verify_tables» "zc_peq")) (H.n + 1) :=
    ⟨_, ownBuf 3 (by norm_num), 0, by rw [e69, pow_zero, mul_one], by simp; omega⟩
  have hsp : BufWin σh bufs (.n (val% «verify_tables» "sp@2")) 13 := by
    rcases Nat.eq_zero_or_pos H.n with h0 | h0
    · refine win (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp, cellsList H.Sz) (mF _ (by simp [LF, vtLfr])) _ 0 13 ?_
        (by rw [cellsList_length])
      rw [z66, h0, pow_zero, mul_one]
      simp only [vtTr, l10Ptr, le_refl, ↓reduceIte]
    · obtain ⟨m, hm⟩ : ∃ m, H.n = m + 1 := ⟨H.n - 1, by omega⟩
      refine win (fps.getD 126 0 + m * fs fn_idx% «verify_tables_loop0» + cert fn_idx% «verify_tables_loop0» (.n
          (val% «verify_tables» "s12.u0.s1.u3.s3#1")),
          cellsList (zcRec H.Sz H.target H.xsR (0 + m + 1)).1)
        (mU _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩))) _ 0 13 ?_
        (by rw [cellsList_length])
      rw [z66, hm, pow_zero, mul_one]
      simp only [vtTr, l10Ptr, show ¬(m + 1 ≤ 0) by omega, ↓reduceIte, show m + 1 - 0 - 1 = m by omega]
  have LW := vtF_loadsInBuf (rd := rd) (w := vtWo H B cert fs fp fps) hl hW hcur hkbt z77
    (fun t ht ↦ vtAB_n_ge hs.hr ht) hcp hpe hsp
  -- statements `vtZtLo ..< vtZtHi`
  have LT := loadsInBuf_mono (b2 := bufs) (fun q hq ↦ ?_)
    (vtZt_inBuf (rd := rd) (w := vtWo H B cert fs fp fps) (args := H.args B)
      (bufs := [(σh (.n (val% «verify_tables» "claim_pool")),
      H.poolW.length)]) (N := H.poolW.length) (by simp) (by simp [VtHonest.poolW, VtHonest.pcW, hx5]; decide))
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    obtain ⟨q', h1, h2, h3⟩ := mem _ (mL (B.pool, H.poolW) (by simp [VtHonest.linL])) _ le_rfl
    exact ⟨q', h1, by rw [h2, p 11 (by norm_num)]; rfl, h3⟩
  -- the body
  have hall := forall_slice_join (a := 0) (l1 := (pos% «verify_tables» "block_index_mle")) (P := P) P1
    (forall_slice_join (l1 := span% «verify_tables» "block_index_mle" "g_zc_n")
      (ofBuf LB) (forall_slice_join (l1 := vtZHi - vtZLo) (ofBuf LZ)
      (forall_slice_join (l1 := vtLastAt - vtFLo) (ofBuf LW) (ofBuf LT))))
  have hlen := vtPre_length_le
  intro q hq
  obtain ⟨s, hsP, e⟩ := List.mem_filterMap.mp hq
  have hs' : s ∈ (vtPre.drop 0).take ((pos% «verify_tables» "block_index_mle") +
      ((span% «verify_tables» "block_index_mle" "g_zc_n") + ((vtZHi - vtZLo) + ((vtLastAt - vtFLo) +
      (vtZtHi - vtZtLo))))) := by
    rw [List.drop_zero, List.take_of_length_le (by simp only [vtZtHi, vtZtLo, vtZHi, vtZLo, vtFLo, vtLastAt] at hlen ⊢; omega)]
    exact hsP
  cases s with
  | atom a =>
    cases a with
    | load d p' off =>
      simp only [Stmt.loadS, Option.some.injEq] at e
      subst e
      exact hall _ hs' d p' off rfl
    | _ => simp [Stmt.loadS] at e
  | _ => simp [Stmt.loadS] at e

end

end
end LeanVM.Guest.B1.Tables
