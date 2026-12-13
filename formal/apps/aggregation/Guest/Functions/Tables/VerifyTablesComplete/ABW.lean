/-
  Guest.Functions.Tables.VerifyTablesComplete.ABW

  `verify_tables`' statements from `2386` on a memory holding its words, at the oracle's valuation:
  the window, the public input's binding and the returns; the allocations' sizes and the dispatches'
  selectors.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABF
import Guest.Functions.Tables.VerifyTablesComplete.APull
import Guest.Functions.Tables.VerifyTables.AsmRun
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The window, the tail and the returns

On a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation: `vtAB_window`
(statements `2386 ..< 5714`, `vtF_complete`: the final check is the specification's, `vt_spec`),
`vtAB_tail` (statements `5714 ..< 5742`, `vtZt_complete`: the last permutation's run, `vt_piR`, is the
state after the run, `Ok.hS'`), `vtAB_rets` (the returns are `retsF`), `vtAB_sizes` (the allocations'
sizes are `sizes`). `vtPre_dispOk`: a dispatch that holds takes one of its arms.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure)
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut ptr_add cellsList_length)
open Common.KeccakHash Common.Parameters Iop
open Common

@[expose] public section

/-- A word of a run, by `getD`. -/
theorem vt_readsGetD {rd : Reader} {p : E} {l : List E} (h : ReadsAt rd p l) {k : ℕ} (hk : k < l.length) :
    LoadHolds rd p k (l.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

/-! ## The dispatches -/

/-- A dispatch has fewer than `64` arms. -/
def dispSmallB : Stmt → Bool
  | .dispatch _ fs _ _ => decide (fs.length < 64)
  | _ => true

theorem vtChunk_dispSmall : ∀ i < 16, (vtChunk i).all dispSmallB = true := by decide +kernel

theorem vtPre_dispSmall {s : Stmt} (hs : s ∈ vtPre) : dispSmallB s = true := by
  obtain ⟨l, hl, hsl⟩ := List.mem_flatten.mp hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  exact List.all_eq_true.mp (vtChunk_dispSmall i (List.mem_range.mp hi)) s hsl

/-- **A dispatch that holds takes one of its arms.** -/
theorem dispOk_of_vsh {C : CallRel} {rd : Reader} {σ : Val} {s : Stmt} (h : VSH C rd σ s)
    (hs : dispSmallB s = true) : DispOk σ s := by
  cases s with
  | dispatch x fs args rets =>
    obtain ⟨j, hj, e, -⟩ := vsh_dispatch.mp h
    simp only [dispSmallB, decide_eq_true_eq] at hs
    exact ⟨j, hj, by omega, e⟩
  | _ => trivial

/-! ## The allocations' sizes -/

theorem word_g34 : word 17179869184 0 = gen ^ 34 := by
  rw [show (17179869184 : ℕ) = 2 ^ 34 by norm_num, word_two_pow (by norm_num)]

set_option maxRecDepth 100000 in
/-- **The allocations' sizes, by the kernel.** -/
theorem vt_allocSz : (vtPre.filterMap Stmt.allocSz).map (fun x ↦ x.2) =
    ([.inl 24, .inl 24, .inl 24, .inl 24] : List (ℕ ⊕ V)) ++
      ((List.range 6).flatMap fun t ↦ ([.inr (.n (vtShV t + 10)), .inr (.n (vtShV t + 14))] : List (ℕ ⊕ V))) ++
      ([.inr (.n 5), .inl 165, .inr (.n 793), .inr (.n 809), .inr (.n 837)] : List (ℕ ⊕ V)) ++
      List.replicate 104 (Sum.inl 9 : ℕ ⊕ V) ++ ([.inl 105, .inl 35, .inl 34, .inl 35] : List (ℕ ⊕ V)) := by
  decide +kernel

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

/-- **The allocations' sizes** are `sizes`. -/
theorem vtAB_sizes (hs : VtShape H) (M : VtMem H B cert fs S₀ fp fps rd) :
    (vtPre.filterMap Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σh s)) = H.sizes := by
  have hl : (H.args B).length = 18 := rfl
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨-, -, -, -, -, -, -, -, -, sSz⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  have hm1 : (vtPre.filterMap Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σh s)) =
      ((vtPre.filterMap Stmt.allocSz).map (fun x ↦ x.2)).map (fun y ↦ y.elim id fun s ↦ logG (σh s)) := by
    rw [List.map_map]; rfl
  have hb : ∀ (v n : ℕ), stmtsEqb [.atom (.const (.n v) (word 17179869184 0))] ((vtAt n).take 1) = true →
      logG (σh (.n v)) = 34 := fun v n hc ↦ by
    rw [vt_constAt hl n hc, word_g34, logG_gen_pow (by norm_num)]
  have hsh : ((List.range 6).flatMap fun t ↦ [(Sum.inr (V.n (vtShV t + 10)) : ℕ ⊕ V),
      Sum.inr (V.n (vtShV t + 14))]).map (fun y ↦ y.elim id fun s ↦ logG (σh s)) = H.shSizes := by
    rw [List.map_flatMap, VtHonest.shSizes]
    refine List.flatMap_congr fun t ht ↦ ?_
    have ht6 := List.mem_range.mp ht
    obtain ⟨e1, e2⟩ := sSz t ht6
    have h1 := hs.hμ33
    simp only [List.map_cons, List.map_nil, Sum.elim_inr]
    rw [e1, e2, logG_gen_pow (by omega), logG_gen_pow (by omega)]
    rfl
  rw [hm1, vt_allocSz]
  simp only [List.map_append, hsh, List.map_cons, List.map_nil, List.map_replicate, Sum.elim_inl,
    Sum.elim_inr, id]
  rw [hb 793 747 (by decide +kernel), hb 809 762 (by decide +kernel), hb 837 792 (by decide +kernel),
    vtAB_param (i := 5) (by norm_num)]
  simp only [VtHonest.args, List.getD_cons_succ, List.getD_cons_zero]
  rw [logG_gen_pow (e := H.μ) (by have := hs.hμ33; unfold VtHonest.μ; omega)]
  rfl

/-- The GKR leaves' values. -/
theorem vtAB_leaves (hs : VtShape H) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 2170) = H.values.getD 0 0 ∧ σh (.n 2216) = H.values.getD 1 0 ∧ σh (.n 2275) = H.values.getD 2 0 := by
  have hl : (H.args B).length = 18 := rfl
  have m : ReadsAt rd (σh (.n 14)) H.values := by
    rw [vtAB_param (by norm_num)]
    exact M.linR (q := (B.leaves, H.values)) (by simp [VtHonest.linLAt, VtHonest.linL])
  have hll := hs.hll
  exact ⟨(vt_readAt hl 2205 (by decide +kernel) (by decide +kernel) (vt_readsGetD m (by omega))).1,
    (vt_readAt hl 2251 (by decide +kernel) (by decide +kernel) (vt_readsGetD m (by omega))).1,
    (vt_readAt hl 2310 (by decide +kernel) (by decide +kernel) (vt_readsGetD m (by omega))).1⟩

/-- `zeta1`'s pointer: own buffer `16`. -/
theorem vtAB_z1Ptr (hs : VtShape H) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 767) = ptr (H.ownJ fs fp 16) := by
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨-, -, -, -, -, s699, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  obtain ⟨-, -, -, -, a16⟩ := vtAllocVars_Z
  rw [s699, vtWo_lt H B cert fs fp fps (by norm_num), ← a16, vtWo_alloc H cert fs fp (by norm_num)]

/-- The evaluations at the window's cursor: past the round words. -/
theorem vtAB_cur5 (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 2367) = ptr B.cur * gen ^ H.cewAt ∧ ReadsAt rd (σh (.n 2367)) H.sentW := by
  obtain ⟨-, Z⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨-, -, -, -, -, -, -, -, z67, -⟩ := Z
  obtain ⟨-, -, -, -, e1607, -⟩ := vtAB_shareVals h hs hS₀ M
  have e : σh (.n 2367) = ptr B.cur * gen ^ H.cewAt := by
    rw [z67, e1607, VtHonest.cewAt]; ring
  refine ⟨e, ?_⟩
  have hlen : (H.xs4 ++ H.bcW ++ H.xsR).length = H.cewAt := by
    simp only [List.length_append, h.hx4, h.hbcW, h.hxR, VtHonest.cewAt]
  rw [e, ← hlen]
  exact (tbReadsAt_append.mp M.cur).2

set_option maxRecDepth 10000 in
/-- **Statements `2386 ..< 5714`**, the window's facts and the evaluations it reads. -/
theorem vtAB_window (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ (vtPre.drop 2386).take 3328, VSH (coreProgram.Rel rd) rd σh s) ∧ VtF rd σh ∧
      vtEvs σh = H.sentW := by
  have hl : (H.args B).length = 18 := rfl
  have hr := hs.hr
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨-, skb, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  obtain ⟨-, Z⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨z0, z1, -, -, -, -, -, -, -, z68⟩ := Z
  obtain ⟨-, e54, -, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  obtain ⟨ex, -⟩ := vtAB_xi h hs hS₀ M
  have et := vtAB_target h hs hS₀ M
  obtain ⟨-, -, bX, b5, -, -, -, -, -, -, -, -, -, -, bP, bC⟩ := vtB_complete (vtAB_hyp h hs hS₀ M)
  have e767 := vtAB_z1Ptr hs M
  obtain ⟨-, hcur⟩ := vtAB_cur5 h hs hn hS₀ M
  have hsl := vtAB_sentW_length h hr
  have hnp := vtAB_n_le hs
  have hkb : ∀ t < 6, σh (.n (20 + t)) = gen ^ H.τ t := by
    intro t ht
    have := skb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = 20 + t by omega] at this
    rw [this, show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  have hW : ReadsAt rd (σh (.n 9)) H.weights := by
    rw [vtAB_param (by norm_num)]
    exact M.linR (q := (B.fpw, H.weights)) (by simp [VtHonest.linLAt, VtHonest.linL])
  have hz1 : ReadsAt rd (σh (.n 767)) (H.point.map (1 + ·)) := by rw [e767]; exact M.z1
  have hpl : H.pts.length = H.n := by simp [VtHonest.pts]
  have hcp : ∀ j ≤ H.n, LoadHolds rd (σh (.n 2354)) j (H.pts.take j).prod := by
    intro j hj
    rw [e54]
    have := vt_readsGetD (M.zC hn) (k := j) (by simp [zcCprodW]; omega)
    rw [zcCprodW, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at this
    rwa [VtHonest.pts, ← List.map_take, List.take_range, min_eq_left hj]
  have hchi : ReadsAt rd (σh (.n 12)) H.chiW := by rw [vtAB_param (by norm_num)]; exact M.chi
  have hpe : EqPrefix rd (σh (.n 2369)) 1 (σh (.n 12)) (σh (.n 767)) H.n := by
    refine ⟨H.chiW, (H.point.map (1 + ·)).take H.n, by simp [VtHonest.chiW, zcChis, zcRkW], by simp; omega,
      hchi, tbReadsAt_take hz1 _, fun j hj ↦ ?_⟩
    rw [e69]
    have := vt_readsGetD (M.zP hn) (k := j) (by simp; omega)
    rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range] at this
  have hch : ∀ i < H.n, LoadHolds rd (σh (.n 12)) (H.n - 1 - i) (H.pts.getD i 0) := by
    intro i hi
    have := vt_readsGetD hchi (k := H.n - 1 - i) (by simp [VtHonest.chiW, zcChis, zcRkW]; omega)
    simpa [VtHonest.chiW, zcChis, zcRkW, VtHonest.pts, List.getD_eq_getElem?_getD, List.getElem?_reverse,
      hi, show H.n - 1 - (H.n - 1 - i) = i by omega, show H.n - 1 - i < H.n by omega] using this
  have sp := vtAB_spRun h hs hn hS₀ M
  have hsp : ∀ i < 5, ∃ v, LoadHolds rd (σh (.n 2366)) (8 + i) v :=
    fun i hi ↦ ⟨_, sp (8 + i) (by rw [cellsList_length]; omega)⟩
  -- the evaluations
  have hevs : vtEvs σh = H.sentW := by
    apply List.ext_getElem (by rw [vtEvs_length, hsl])
    intro k h1 _
    have hk : k < vtNEv := by simpa [vtEvs] using h1
    rw [← List.getD_eq_getElem _ 0 h1, vtEvs_getD _ hk,
      (vtF_evRead (w := vtWo H B cert fs fp fps) hl hcur (by rw [hsl]) hk).2, List.getD_eq_getElem _ _ (by omega)]
  have hevsT := vtAB_evsT_eq h hr hevs
  -- the final check
  obtain ⟨l0, l1, l2⟩ := vtAB_leaves hs M
  obtain ⟨a, b, c, d, hx⟩ : ∃ a b c d, H.xs4 = [a, b, c, d] := by
    match H.xs4, h.hx4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have bX' : [σh (.n 822), σh (.n 826), σh (.n 1148), σh (.n 1162)] = [a, b, c, d] := bX.trans hx
  obtain ⟨x1, x2, x3, x4⟩ : σh (.n 822) = a ∧ σh (.n 826) = b ∧ σh (.n 1148) = c ∧ σh (.n 1162) = d := by
    simpa only [List.cons.injEq, and_true] using bX'
  have b5' : σh (.n 1560) = H.bcW.getD 0 0 := b5
  have p10 : σh (.n 10) = H.beta := vtAB_param (by norm_num)
  have t := vtAB_terms h
  rw [hx] at t
  simp only [List.getD_cons_zero, List.getD_cons_succ] at t
  have hfin : (termsPure ((powers (σh (.n 2330)) 5).take 2) ((powers (σh (.n 2330)) 5).drop 2) H.pts.reverse
      (List.zip (vtRows (tableHeightsOf H.rows)
        (vtAcc2 (layoutOf H.bc H.lm H.rows) H.weights (σh (.n 10)) H.point [σh (.n 822), σh (.n 826)]
          (σh (.n 1148)) (σh (.n 1162)) (σh (.n 1560)) (σh (.n 2170)) (σh (.n 2216)) (σh (.n 2275))).1
            H.point H.pts) (vtEvsT σh)) 0 0 []).1 = σh (.n 2368) := by
    rw [ex, p10, x1, x2, x3, x4, b5', l0, l1, l2, hevsT, z68, et]
    exact t.symm.trans (vt_spec h).2.1
  obtain ⟨fV, hF, -, -⟩ := vtF_complete (rd := rd) (w := vtWo H B cert fs fp fps) hl H.bc hs.hbc hr hkb bP bC
    (vt_pull_good hl) hz1 z1 hs.hwl hW z0 (fun t ht ↦ vtAB_n_ge hr ht) hnp hpl hcp hpe hch hsp hsl hcur hfin
  exact ⟨fV, hF, hevs⟩

/-- **Statements `5714 ..< 5742`**: the public input's binding, the run returned. -/
theorem vtAB_tail (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ (vtPre.drop 5714).take 28, VSH (coreProgram.Rel rd) rd σh s) ∧ ZtOut σh ∧ σh (.n 6261) = H.rm ∧
      σh (.n 6288) = ptr (vtRunAt cert 6261 fp) := by
  have hl : (H.args B).length = 18 := rfl
  obtain ⟨-, hF, hevs⟩ := vtAB_window h hs hn hS₀ M
  obtain ⟨-, hS, -, -⟩ := vtAB_share h hs hS₀ M
  have hz := vt_padRunS hS (by decide)
  have hc := vt_cap_capOf hF (vt_stateAt_cells (vtAB_spRun h hs hn hS₀ M)).ptrOf
  have kk := vtB_keccakAt (rd := rd) (wo := vtWo H B cert fs fp fps) (ins := [.n 4671, .n 4672, .n 1543, .n 1543,
    .n 1543, .n 1544, .n 1545, .n 1546, .n 4665, .n 4666, .n 4667, .n 4668, .n 4669]) (outs := vRun 6261 13)
    (z := 1543) hl 5714 (by decide +kernel) rfl (by simp)
    ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero, (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩
  have hK : VtHS 5714 5715 rd σh := VtHS.of_vsh (vt_blockR hl 5714 1 [.atom (.keccak ([.n 4671, .n 4672, .n 1543,
    .n 1543, .n 1543, .n 1544, .n 1545, .n 1546, .n 4665, .n 4666, .n 4667, .n 4668, .n 4669] ++ zeroSlots 1543)
      (vRun 6261 13) fsFlags)] (by decide +kernel) fun s hs _ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact kk)
  obtain ⟨e61, hrun⟩ := vt_piR hF hz (hK.sliceAt vtLastAt [vtLastT] vtLast_check) hc
  have hE : vtEvalFs (zcRec H.Sz H.target H.xsR H.n).1 σh = H.s3 := by rw [vtEvalFs, hevs]; rfl
  rw [hE] at e61 hrun
  rw [← h.hS'] at hrun
  have e61' : σh (.n 6261) = H.rm := e61
  have e6288 : σh (.n 6288) = ptr (vtRunAt cert 6261 fp) := by
    have g := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 5733
      (.atom (.frameAddr (.n 6288) (vRun 6261 13))) (by decide +kernel)
    simp only [GoodS, fixNe, Good] at g
    rw [g, vtWo_ge H B cert fs fp fps (by norm_num)]; exact (vtWb_frames H cert fs fp).2.2
  have hfa : ∀ k < 13, LoadHolds rd (σh (.n 6288)) k (σh (.n (6261 + k))) := by
    intro k hk
    rw [e6288]
    have l := M.run6261 k (by rw [cellsList_length]; exact hk)
    have r := hrun k hk
    simp only [vRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some] at r
    rw [r]
    convert l using 1
    interval_cases k <;> rfl
  have m0 : ReadsAt rd (ptr B.pool) H.poolW :=
    M.linR (q := (B.pool, H.poolW)) (by simp [VtHonest.linLAt, VtHonest.linL])
  rw [VtHonest.poolW] at m0
  have m := (tbReadsAt_append.mp m0).2
  have hnc : nColEvals = 189 := by decide
  have hp : ∀ c < 2, LoadHolds rd (σh (.n 11)) (193 + c) (H.pcW.getD c 0) := by
    intro c hc
    have := vt_readsGetD m (k := c) (by simp [VtHonest.pcW]; omega)
    rw [loadHolds_mul_gen_pow] at this
    simp only [List.length_append, List.length_replicate, h.hx4, hnc] at this
    rw [vtAB_param (i := 11) (by norm_num)]
    exact this
  have e2 : σh (.n 2) = (digestHalves H.pi).1 := vtAB_param (by norm_num)
  have e3 : σh (.n 3) = (digestHalves H.pi).2 := vtAB_param (by norm_num)
  obtain ⟨tV, tOut⟩ := vtZt_complete (rd := rd) (w := vtWo H B cert fs fp fps) hl hfa
    (by rw [e2, e3, e61']; exact hp 0 (by norm_num)) (by rw [e2, e3, e61']; exact hp 1 (by norm_num))
  exact ⟨tV, tOut, e61', e6288⟩

/-- **The returns** are `retsF`. -/
theorem vtAB_rets (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) : vtRets.map σh = H.retsF B cert fp := by
  obtain ⟨-, Z⟩ := vtAB_zsetup h hs hn hS₀ M
  obtain ⟨z0, -⟩ := Z
  obtain ⟨-, -, -, -, -, e1610⟩ := vtAB_shareVals h hs hS₀ M
  obtain ⟨-, ⟨t0, t1, t2, t3, t4, t5⟩, e61, e88⟩ := vtAB_tail h hs hn hS₀ M
  obtain ⟨ec, -⟩ := vtAB_cur5 h hs hn hS₀ M
  have hsl := vtAB_sentW_length h hs.hr
  have hwl : H.words.length = H.cewAt + vtNEv := by
    simp only [VtHonest.words, List.length_append, h.hx4, h.hbcW, h.hxR, hsl, VtHonest.cewAt]
  simp only [vtRets, List.map_cons, List.map_nil, VtHonest.retsF, List.cons.injEq, and_true]
  refine ⟨t0.trans e88, t1.trans ?_, t2.trans z0, t3.trans e1610, t4.trans e61, t5.trans ec⟩
  rw [ec, hwl, pow_add, mul_assoc]

end

end
end LeanVM.Guest.Functions.Tables
