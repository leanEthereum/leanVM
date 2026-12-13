/-
  Guest.Functions.Tables.VerifyTablesComplete.ABZ

  `verify_tables`' statements `2312 ..< 2386` on a memory holding its words, at the oracle's
  valuation: the batching challenge, the target, the rounds loop and the equality prefix.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABS
public import Guest.Functions.Tables.VerifyTablesComplete.ZSetup
import Guest.Functions.Tables.Kids.Loop10R
import Guest.Functions.Tables.VerifyTables.AsmRun
import Guest.Functions.KeccakGkr.LoopRuns
import Iop.ToMathlib.List
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The table sumcheck's setup

On a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation:

`vtAB_n_ge`, `vtAB_n_ex`: the round count is the largest height. `VtMem.zR`, `zC`, `zK`, `zP`, `z1`: the
records, the running products, the challenges, the prefix weights and `zeta1` in the own buffers.
`vtAB_xi`: the batching challenge's permutation's run is the state the rounds start from
(`vt_xiR`), its challenge `ξ`. `vtAB_target`: the target is the honest one. `vtAB_zsetup`: statements
`2312 ..< 2386` hold (`vtZ_complete`, the rounds loop's relation by `vt_loopRel`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut ptr_add cellsList_length)
open Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

theorem vtAB_n_ge {H : VtHonest} (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) : H.τ t ≤ H.n := by
  have := (List.foldl_max_ge (tableHeightsOf H.rows) 0).2 (H.τ t) (by
    rw [vt_tableHeights_eq hr]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  exact this

theorem vtAB_n_ex {H : VtHonest} (hr : H.rows.length = 6) : ∃ t < 6, H.τ t = H.n := by
  rcases List.foldl_max_mem (tableHeightsOf H.rows) 0 with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := vtAB_n_ge (H := H) hr (t := 0) (by norm_num)
    unfold VtHonest.n at this ⊢; rw [h] at this ⊢; omega
  · rw [vt_tableHeights_eq hr] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    refine ⟨t, List.mem_range.mp ht, ?_⟩
    show vtHt H.rows t = (tableHeightsOf H.rows).foldl max 0
    rw [vt_tableHeights_eq hr]; exact e

theorem vtAB_n_le {H : VtHonest} (hs : VtShape H) : H.n ≤ H.point.length := by
  obtain ⟨t, ht, e⟩ := vtAB_n_ex hs.hr
  rw [← e]; exact hs.hτμ t ht

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

set_option maxRecDepth 100000 in
/-- The table sumcheck's own buffers' words. -/
theorem ownW_getD_Z (tr : ℕ → E) {k : ℕ} (_hk : k < 4) : (H.ownW B tr).getD (125 + k) [] =
    [(zcRoundsW tr H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
        List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k [] := by
  unfold VtHonest.ownW
  rw [List.getD_append_right _ _ _ _ (by simp [VtHonest.shW_length])]
  congr 1
  simp [VtHonest.shW_length]

end VtHonest

theorem vtAB_take2 {xs : List E} (h : xs.length = 4) : xs.take 2 = [xs.getD 0 0, xs.getD 1 0] := by
  match xs, h with
  | [a, b, c, d], _ => rfl

theorem tailSC_succ_fst (D : VtKidsIn) (k : ℕ) : (D.tailSC (k + 1)).1 = (D.tailSq k).2.state := rfl

/-- Tail round `k`'s state after its squeeze: the slot sumcheck's before round `k + 2`. -/
theorem vt_tailSq_state (H : VtHonest) (B : VtBases) (fs : FnId → ℕ) (k : ℕ) :
    ((H.kidsIn0 B fs).tailSq k).2.state = (H.bcR (k + 2)).1.state := by
  rw [← tailSC_succ_fst]
  have e := congrArg Prod.fst (vt_tail_bcR H B fs (k + 1)).1
  exact e

/-- The batching challenge's sponge: the share's value absorbed after the slot sumcheck. -/
theorem vt_xiFs_eq {H : VtHonest} {σ : Val} (hx : σ (.n 1610) = H.bv) :
    vtXiFs (H.bcR (2 + 2)).1.state σ = H.sB := by
  have e5 : (H.bcR 4).1 = ⟨(H.bcR 4).1.state, []⟩ := bcR_fst H 3
  have e6 : H.sB = (H.bcR 4).1.absorb H.bv dsObserve := by
    simp only [VtHonest.sB, bcEnd, VtHonest.bcR, VtHonest.share, VtHonest.bv, busBits]
  rw [e6, vtXiFs, hx, ← e5]

/-- The target: the totals weighted by `ξ`'s last three powers. -/
theorem vt_target_eq (H : VtHonest) (T0 T1 T2 : E) (h0 : T0 = H.busH.totals.getD 0 0)
    (h1 : T1 = H.busH.totals.getD 1 0) (h2 : T2 = H.busH.totals.getD 2 0) :
    H.ξ ^ 2 * T0 + H.ξ ^ 3 * T1 + H.ξ ^ 4 * T2 = H.target := by
  subst h0 h1 h2
  simp only [VtHonest.target, VtHonest.nC, vt_nConstraints]
  rw [show 2 + nTrees = 5 from rfl, vt_powers_drop]
  simp only [VtHonest.busH, vtBus, dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons,
    List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- The bus totals, by the sides' accumulations. -/
theorem vtAB_busH_totals {H : VtHonest} (hx4 : H.xs4.length = 4) : H.busH.totals =
    [(vtAcc0 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs4.getD 0 0, H.xs4.getD 1 0]
        (H.bcW.getD 0 0) (H.values.getD 0 0)).2,
      (vtAcc1 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs4.getD 0 0, H.xs4.getD 1 0]
        (H.xs4.getD 2 0) (H.xs4.getD 3 0) (H.bcW.getD 0 0) (H.values.getD 0 0) (H.values.getD 1 0)).2,
      (vtAcc2 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs4.getD 0 0, H.xs4.getD 1 0]
        (H.xs4.getD 2 0) (H.xs4.getD 3 0) (H.bcW.getD 0 0) (H.values.getD 0 0) (H.values.getD 1 0)
        (H.values.getD 2 0)).2] := by
  simp only [VtHonest.busH, vtBus, vtAB_take2 hx4]
  rfl

/-- Honest words padded to their allocation read their own prefix. -/
theorem vt_reads_unpad {rd : Reader} {p : E} {l pad : List E} {m : ℕ} (h : ReadsAt rd p (l.take m ++ pad))
    (hl : l.length ≤ m) : ReadsAt rd p l := by
  rw [List.take_of_length_le hl] at h; exact (tbReadsAt_append.mp h).1

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

theorem VtMem.ownZ (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 4) :
    ReadsAt rd (ptr (H.ownJ fs fp (125 + k))) ([(zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target
        (vtCurZ B) H.xsR H.n).take 105 ++ List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k []) := by
  have := M.ownR (j := 125 + k) (by omega)
  rwa [VtHonest.ownF, H.ownW_getD_Z B _ hk] at this

theorem VtMem.zR (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 125))
      (zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target (vtCurZ B) H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 0) (by norm_num)) (by rw [zcRoundsW_len]; omega)

theorem VtMem.zC (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 126)) (zcCprodW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 1) (by norm_num)) (by simp [zcCprodW]; omega)

theorem VtMem.zK (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 127)) (zcRkW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 2) (by norm_num)) (by simp [zcRkW]; omega)

theorem VtMem.zP (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 128))
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))) :=
  vt_reads_unpad (M.ownZ (k := 3) (by norm_num)) (by simp; omega)

theorem VtMem.z1 (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr (H.ownJ fs fp 16)) (H.point.map (1 + ·)) := by
  have := M.ownR (j := 16) (by norm_num)
  rwa [VtHonest.ownF, H.ownW_getD_ne B _ (fun _ ↦ 0) (by norm_num),
    show (H.ownW B fun _ ↦ 0).getD 16 [] = H.ownW0 B (16 + 0) from rfl, VtHonest.ownW0_mid H B (by norm_num)] at this

theorem VtMem.chi (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.chi) H.chiW :=
  M.linR (q := (B.chi, H.chiW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem vtAllocVars_Z : vtAllocVars.getD 125 0 = 2353 ∧ vtAllocVars.getD 126 0 = 2354 ∧
    vtAllocVars.getD 127 0 = 2359 ∧ vtAllocVars.getD 128 0 = 2369 ∧ vtAllocVars.getD 16 0 = 767 := by
  decide +kernel

/-- **The table sumcheck's buffers' pointers.** -/
theorem vtAB_zPtrs :
    σh (.n 2353) = ptr (H.ownJ fs fp 125) ∧ σh (.n 2354) = ptr (H.ownJ fs fp 126) ∧
      σh (.n 2359) = ptr (H.ownJ fs fp 127) ∧ σh (.n 2369) = ptr (H.ownJ fs fp 128) := by
  have hl : (H.args B).length = 18 := rfl
  obtain ⟨a5, a6, a7, a8, -⟩ := vtAllocVars_Z
  have e : ∀ (p d j k : ℕ), stmtsEqb [.atom (.hint (.alloc (.n d) k))] ((vtAt p).take 1) = true →
      1610 ≤ d → vtAllocVars.getD j 0 = d → j < 129 → σh (.n d) = ptr (H.ownJ fs fp j) := by
    intro p d j k heq hd hj hj'
    rw [vt_allocAt hl p heq, vtWo_ge H B cert fs fp fps hd, ← hj, vtWo_alloc H cert fs fp hj']
  exact ⟨e 2363 2353 125 105 (by decide +kernel) (by norm_num) a5 (by norm_num),
    e 2364 2354 126 35 (by decide +kernel) (by norm_num) a6 (by norm_num),
    e 2373 2359 127 34 (by decide +kernel) (by norm_num) a7 (by norm_num),
    e 2384 2369 128 35 (by decide +kernel) (by norm_num) a8 (by norm_num)⟩

/-- The statements the batching challenge's permutation reads, and it. -/
noncomputable def vtXiRest : List Stmt := [
    .atom (.load (.n 2325) (.n 1606) 8), .atom (.load (.n 2326) (.n 1606) 9),
    .atom (.load (.n 2327) (.n 1606) 10), .atom (.load (.n 2328) (.n 1606) 11),
    .atom (.load (.n 2329) (.n 1606) 12),
    .atom (.keccak ([.n 1611, .n 1612, .n 1543, .n 1543, .n 1543, .n 1544, .n 1545, .n 1546, .n 2325, .n 2326,
      .n 2327, .n 2328, .n 2329] ++ zeroSlots 1543) (vRun 2330 13) fsFlags)]

theorem vtXiRest_eq : stmtsEqb (((vtAt 2347).take 6).filter (fun s ↦ !autoB s)) vtXiRest = true := by
  decide +kernel

/-- **The batching challenge**: its permutation's run is the state the rounds start from. -/
theorem vtAB_xi (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 2330) = H.ξ ∧ RunOf σh (vRun 2330 13) H.Sz := by
  have hl : (H.args B).length = 18 := rfl
  obtain ⟨-, hS, -, -⟩ := vtAB_share h hs hS₀ M
  obtain ⟨-, -, -, -, -, e1610⟩ := vtAB_shareVals h hs hS₀ M
  obtain ⟨t0, -, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  have e1606 : σh (.n 1606) = ptr (fps.getD 124 0 + cert fn_idx% «opening_tail_round» (.n 20)) := t0
  have m := M.otr (k := 2) (by norm_num)
  have hz : σh (.n 1543) = 0 ∧ σh (.n (1543 + 1)) = 0 :=
    ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero, (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩
  have hX : VtHS 2347 2353 rd σh := by
    refine VtHS.of_vsh (vt_blockR hl 2347 6 vtXiRest vtXiRest_eq fun s hs _ ↦ ?_)
    simp only [vtXiRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    have ld : ∀ i < 5, ∃ v, LoadHolds rd (σh (.n 1606)) (8 + i) v :=
      fun i hi ↦ ⟨_, by rw [e1606]; exact m (8 + i) (by rw [cellsList_length]; omega)⟩
    obtain ⟨v0, l0⟩ := ld 0 (by norm_num)
    obtain ⟨v1, l1⟩ := ld 1 (by norm_num)
    obtain ⟨v2, l2⟩ := ld 2 (by norm_num)
    obtain ⟨v3, l3⟩ := ld 3 (by norm_num)
    obtain ⟨v4, l4⟩ := ld 4 (by norm_num)
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (vt_readAt hl 2347 (by decide +kernel) (by decide +kernel) l0).2
    · exact (vt_readAt hl 2348 (by decide +kernel) (by decide +kernel) l1).2
    · exact (vt_readAt hl 2349 (by decide +kernel) (by decide +kernel) l2).2
    · exact (vt_readAt hl 2350 (by decide +kernel) (by decide +kernel) l3).2
    · exact (vt_readAt hl 2351 (by decide +kernel) (by decide +kernel) l4).2
    · exact vtB_keccakAt hl 2352 (by decide +kernel) rfl rfl hz
  have hpv : FsPackOk σh (.n 1610) 1611 dsObserve :=
    ⟨vt_copyAt hl 1645 (by decide +kernel), vt_constAt hl 1646 (by decide +kernel)⟩
  obtain ⟨ex, hr⟩ := vt_xiR (vt_padRunS hS (by decide)) hX (S4 := ((H.kidsIn0 B fs).tailSq 2).2.state)
    (by rw [e1606]; exact vt_stateAt_cells m) hpv
  have hF : vtXiFs ((H.kidsIn0 B fs).tailSq 2).2.state σh = H.sB := by
    rw [vt_tailSq_state H B fs 2]
    exact vt_xiFs_eq e1610
  rw [hF] at ex hr
  exact ⟨ex, hr⟩

/-- **The target**: the bus totals weighted by `ξ`'s last three powers. -/
theorem vtAB_target (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 2352) = H.target := by
  have hl : (H.args B).length = 18 := rfl
  have hx4 := h.hx4
  obtain ⟨ex, -⟩ := vtAB_xi h hs hS₀ M
  obtain ⟨-, -, -, -, -, T0, T1, T2, -⟩ := vtB_complete (vtAB_hyp h hs hS₀ M)
  dsimp only at T0 T1 T2
  have p0 : σh (.n 2343) = 1 := (zK hl 2353 2343 (word 1 0) (by decide +kernel)).trans word_one
  have p1 : σh (.n 2344) = σh (.n 2330) ^ 1 := by
    rw [zM hl 2354 2344 2343 2330 (by omega) (by omega) (by decide +kernel), p0, one_mul, pow_one]
  have p2 : σh (.n 2345) = σh (.n 2330) ^ 2 := by
    rw [zM hl 2355 2345 2344 2330 (by omega) (by omega) (by decide +kernel), p1, ← pow_succ]
  have p3 : σh (.n 2346) = σh (.n 2330) ^ 3 := by
    rw [zM hl 2356 2346 2345 2330 (by omega) (by omega) (by decide +kernel), p2, ← pow_succ]
  have p4 : σh (.n 2347) = σh (.n 2330) ^ 4 := by
    rw [zM hl 2357 2347 2346 2330 (by omega) (by omega) (by decide +kernel), p3, ← pow_succ]
  rw [zA hl 2362 2352 2350 2351 (by decide +kernel), zA hl 2360 2350 2348 2349 (by decide +kernel),
    zM hl 2358 2348 2345 2171 (by omega) (by omega) (by decide +kernel),
    zM hl 2359 2349 2346 2217 (by omega) (by omega) (by decide +kernel),
    zM hl 2361 2351 2347 2276 (by omega) (by omega) (by decide +kernel), p2, p3, p4, ex]
  refine vt_target_eq H _ _ _ ?_ ?_ ?_
  · rw [show (2171 : ℕ) = val% «verify_tables» "bus_table_total[0]" from rfl, T0, vtAB_busH_totals hx4]
    simp only [List.getD_cons_zero]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]
  · rw [show (2217 : ℕ) = val% «verify_tables» "bus_table_total[1]" from rfl, T1, vtAB_busH_totals hx4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]
  · rw [show (2276 : ℕ) = val% «verify_tables» "bus_table_total[2]" from rfl, T2, vtAB_busH_totals hx4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]

/-- The last tail round's returned run, through `1606`. -/
theorem vtAB_cap1606 (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (σh (.n 1606)) (cellsList ((H.kidsIn0 B fs).tailSq 2).2.state) := by
  obtain ⟨t0, -, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  rw [show 1606 = 1598 + 4 * 2 from rfl, t0]
  exact M.otr (k := 2) (by norm_num)

/-- **The rounds loop's relation**, on the memory. -/
theorem vtAB_loop (h : H.Ok) (hn : H.n < 31) (M : VtMem H B cert fs S₀ fp fps rd) (hn0 : 0 < H.n) :
    coreProgram.Rel rd fn_idx% «verify_tables_loop0»
      [1, gen ^ H.n, σh (.n 2353), σh (.n 15), σh (.n 2359), σh (.n 2354)] [] := by
  obtain ⟨e53, e54, e59, -⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  rw [e53, e54, e59]
  refine vt_loopRel h.hxR hn0 _ (B.cur + 14) _ _ (vtRunAt cert 2330 fp) (fps.getD 125 0) _ ?_ fun j hj ↦ M.loopR hj
  intro q hq
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have e : recsW (l10Ptr fs cert 0 (vtRunAt cert 2330 fp) (fps.getD 125 0)) H.Sz H.target (ptr (B.cur + 14))
        H.xsR 0 H.n = zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target (vtCurZ B) H.xsR H.n := by
      simp only [recsW, zcRoundsW, Nat.sub_zero, Nat.zero_add]
      rfl
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [e]
    exact M.zR hn
  · exact M.run2330
  · have m := (tbReadsAt_append.mp (tbReadsAt_append.mp M.cur).1).2
    rwa [List.length_append, h.hx4, h.hbcW, ← ptr_add] at m
  · exact M.zK hn
  · exact M.zC hn

set_option maxRecDepth 100000 in
/-- **Statements `2312 ..< 2386`.** -/
theorem vtAB_zsetup (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ (vtPre.drop 2312).take 74, VSH (coreProgram.Rel rd) rd σh s) ∧
      ZOut σh (vtWo H B cert fs fp fps) H.Sz (vtTr fs cert fp (fps.getD 125 0)) H.xsR H.n := by
  have hl : (H.args B).length = 18 := rfl
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨-, skb, -, -, -, s699, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  obtain ⟨-, -, -, -, e1607, -⟩ := vtAB_shareVals h hs hS₀ M
  obtain ⟨-, hrun⟩ := vtAB_xi h hs hS₀ M
  have et := vtAB_target h hs hS₀ M
  obtain ⟨e53, e54, e59, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  obtain ⟨-, -, -, -, a16⟩ := vtAllocVars_Z
  have g := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 2365
    (.atom (.frameAddr (.n 2355) (vRun 2330 13))) (by decide +kernel)
  simp only [GoodS, fixNe, Good] at g
  have e2355 : σh (.n 2355) = ptr (vtRunAt cert 2330 fp) := by
    rw [g, vtWo_ge H B cert fs fp fps (by norm_num)]; exact (vtWb_frames H cert fs fp).2.1
  have e767 : σh (.n 767) = ptr (H.ownJ fs fp 16) := by
    rw [s699, vtWo_lt H B cert fs fp fps (by norm_num), ← a16, vtWo_alloc H cert fs fp (by norm_num)]
  have hcap := vtAB_cap1606 (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps) (rd := rd) M
  refine vtZ_complete (rd := rd) (w := vtWo H B cert fs fp fps) hl (m := H.point.length) (n := H.n) (τ := H.τ)
    (fun t ht ↦ vtAB_n_ge hs.hr ht) (vtAB_n_ex hs.hr) (vtAB_n_le hs) (by have := hs.hμ33; omega)
    (vtAB_param (by norm_num)) ?_ (fun i hi ↦ M.low i (by norm_num; omega))
    ((vtWo_ge H B cert fs fp fps (by norm_num)).trans (vtWo_misc H cert fs fp).2.1)
    (fun i hi ↦ ⟨_, hcap (8 + i) (by rw [cellsList_length]; omega)⟩) ?_ (S0 := H.Sz)
    (tr := vtTr fs cert fp (fps.getD 125 0)) ?_ h.hxR ?_ ?_ ?_ ?_ (zs1 := H.point.map (1 + ·)) ?_
    (by simpa using vtAB_n_le hs) ?_ ?_
  · intro t ht
    have := skb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = 20 + t by omega] at this
    rw [this, show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  · intro k hk
    rw [e2355]
    have l := M.run2330 k (by rw [cellsList_length]; exact hk)
    have r := hrun k hk
    simp only [vRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some] at r
    rw [r]
    convert l using 1
    interval_cases k <;> rfl
  · rw [e2355]; simp [vtTr, l10Ptr]
  · rw [e53, et, e1607, mul_assoc, ← pow_succ, ← ptr_add]
    exact M.zR hn
  · rw [e54, et]; exact M.zC hn
  · rw [e59, et]; exact M.zK hn
  · rw [vtAB_param (by norm_num), et]; exact M.chi
  · rw [e767]; exact M.z1
  · rw [e69, et]; exact M.zP hn
  · intro hn0
    exact vtAB_loop h hn M hn0

end

end
end LeanVM.Guest.Functions.Tables
