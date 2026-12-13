/-
  Guest.Functions.Tables.VerifyTablesComplete.ABS

  `verify_tables`' statements `0 ..< 2312` on a memory holding its words, at the oracle's valuation:
  the prefix, the bytecode share and its tail rounds, the bus sides.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABDefs
import Guest.Functions.FiatShamir.TailRoundP
import Guest.Functions.KeccakGkr.LoopRuns
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# Up to the table sumcheck

On a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation:

`vtAB_share`: statements `0 ..< 1628` hold (`vtP_holds`, `vtB_share0`), and the share's second
permutation's run is the state before the slot sumcheck's round `1` (`vt_share_run`). `vtAB_tail`: the
tail rounds' arguments are their honest data (`VtTailArgs`' first part), their returns are their
meaning on the returned runs (`vt_otr_meaning`), the slot point is `bc_point`'s and the last claim the
accepted one (`vt_bcReq`). `vtAB_bus`: statements `0 ..< 2312` hold (`vtB_complete`), with the values
the table sumcheck reads.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut ptr_add)
open Common.Transcript
open Common Common.Parameters

@[expose] public section

/-- A run of a state's cells holds its capacity. -/
theorem vt_capAt_cells {rd : Reader} {p : E} {S : KeccakState} (h : ReadsAt rd p (cellsList S)) :
    CapAt rd p (capOf S) := by
  have hp := (vt_stateAt_cells h).ptrOf
  refine ⟨by simp [capOf], fun j hj ↦ ?_⟩
  have l := h (8 + j) (by simp [cellsList]; omega)
  rwa [hp.2 j hj _ l] at l

/-- **A tail round's meaning** on the run it absorbs from, its two words and the run it returns. -/
theorem vt_otr_meaning {rd : Reader} {pfs cur claim tabs p cur' claim' r c0 c2 : E} {S : KeccakState}
    (hS : ReadsAt rd pfs (cellsList S)) (hc : ReadsAt rd cur [c0, c2])
    (hp : ReadsAt rd p (cellsList (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state)))
    (h1 : cur' = cur * gen ^ 2) (hr : r = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1)
    (h2 : claim' = c0 + r * (claim + (1 + r) * c2)) :
    MeaningOpeningTailRound rd [pfs, cur, claim, tabs] [p, cur', claim', r] := by
  have e := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  refine ⟨c0, c2, hc, capOf S, vt_capAt_cells hS, ?_⟩
  dsimp only
  rw [e]
  exact ⟨p, vt_stateAt_cells hp, by rw [h1, h2, hr]⟩

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

theorem VtMem.cur (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr B.cur) (H.xs4 ++ H.bcW ++ H.xsR ++ H.sentW) :=
  M.linR (q := (B.cur, H.curW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem VtMem.fs0 (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.fsE) (cellsList S₀) :=
  M.linR (q := (B.fsE, cellsList S₀)) (by simp [VtHonest.linLAt])

theorem VtMem.bcp (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.bcp) H.slots :=
  M.linR (q := (B.bcp, H.slots)) (by simp [VtHonest.linLAt, VtHonest.linL])

/-- The bytecode share's words, at the cursor. -/
theorem VtMem.bcWord (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {i : ℕ} (hi : i < 10) :
    LoadHolds rd (ptr B.cur) (4 + i) (H.bcW.getD i 0) := by
  have m := (tbReadsAt_append.mp (tbReadsAt_append.mp M.cur).1).1
  have := m (4 + i) (by simp [h.hx4, h.hbcW]; omega)
  rw [List.getElem_append_right (by simp [h.hx4])] at this
  simp only [h.hx4, Nat.add_sub_cancel_left] at this
  rw [List.getD_eq_getElem _ _ (by rw [h.hbcW]; exact hi)]
  exact this

theorem vtAB_param {i : ℕ} (hi : i < 18) : σh (.n i) = (H.args B).getD i 0 := vt_param rfl hi

/-- **Statements `0 ..< 1628`**, and the share's second permutation's run. -/
theorem vtAB_share (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ vtPre.take 1628, VSH (coreProgram.Rel rd) rd σh s) ∧ VtHS 0 1628 rd σh ∧
      σh (.n 1576) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧
      RunOf σh (vRun 1576 13) (H.bcR 1).1.state := by
  have hl : (H.args B).length = 18 := rfl
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  have P0 := vtP_holds H B cert fs S₀ fp le_rfl h hs M.low M.linP hw
  have m0 := M.fs0
  have p0 : σh (.n 0) = ptr B.fsE := vtAB_param (by norm_num)
  have p1 : σh (.n 1) = ptr B.cur := vtAB_param (by norm_num)
  have S1 := vtB_share0 (rd := rd) (w := vtWo H B cert fs fp fps) hl
    (fun i hi ↦ ⟨_, by rw [p0]; exact m0 (8 + i) (by simp [cellsList]; omega)⟩)
    (fun i hi ↦ ⟨_, by rw [p1]; exact M.bcWord h (by omega)⟩)
  have hall := forall_slice_join (a := 0) (l1 := 1598) (l2 := 30) (by simpa using P0) S1
  have hS : VtHS 0 1628 rd σh := VtHS.of_vsh (by simpa using hall)
  have hcur : ReadsAt rd (σh (.n 1)) (H.xs4 ++ H.bcW) := by
    rw [p1]; exact (tbReadsAt_append.mp (tbReadsAt_append.mp M.cur).1).1
  obtain ⟨e1576, hrun, -⟩ := vt_share_run h.toR hS hS₀ (by rw [p0]; exact (vt_stateAt_cells m0).ptrOf) hcur
  exact ⟨by simpa using hall, hS, e1576, hrun⟩

/-- The tail rounds' returns: the oracle's. -/
theorem vtAB_otrRet {k c : ℕ} (hk : k < 3) (hc : c < 4) :
    σh (.n (1598 + 4 * k + c)) = (H.otrRets B fs cert (fps.getD (122 + k) 0) k).getD c 0 := by
  have hl : (H.args B).length = 18 := rfl
  have g1 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 1638
    (.call fn_idx% «opening_tail_round» [.n 1595, .n 1597, .n 1594, .n 15] [.n 1598, .n 1599, .n 1600, .n 1601])
    (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 1640
    (.call fn_idx% «opening_tail_round» [.n 1598, .n 1599, .n 1600, .n 15] [.n 1602, .n 1603, .n 1604, .n 1605])
    (by decide +kernel)
  have g3 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 1642
    (.call fn_idx% «opening_tail_round» [.n 1602, .n 1603, .n 1604, .n 15] [.n 1606, .n 1607, .n 1608, .n 1609])
    (by decide +kernel)
  simp only [GoodS, fixNe] at g1 g2 g3
  have e : σh (.n (1598 + 4 * k + c)) = vtWo H B cert fs fp fps (1598 + 4 * k + c) := by
    interval_cases k <;> interval_cases c
    all_goals first
      | exact g1 _ (by decide) | exact g2 _ (by decide) | exact g3 _ (by decide)
  rw [e]
  have e2 := congrArg (fun l ↦ l.getD c 0) (vtWo_otr H B cert fs fp fps hk)
  rw [← e2, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- The tail rounds' returns, by kind. -/
theorem vtAB_otrVals {k : ℕ} (hk : k < 3) :
    σh (.n (1598 + 4 * k)) = ptr (fps.getD (122 + k) 0 + cert fn_idx% «opening_tail_round» (.n 20)) ∧
      σh (.n (1599 + 4 * k)) = ptr (B.cur + 7 + 2 * (k + 1)) ∧
      σh (.n (1600 + 4 * k)) = ((H.kidsIn0 B fs).tailSC (k + 1)).2 ∧
      σh (.n (1601 + 4 * k)) = ((H.kidsIn0 B fs).tailSq k).1 := by
  have r := fun c (hc : c < 4) ↦ vtAB_otrRet (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) hk hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [VtHonest.otrRets] using r 0 (by norm_num)
  · have := r 1 (by norm_num)
    rw [show 1598 + 4 * k + 1 = 1599 + 4 * k by omega] at this
    rw [this]
    simp only [VtHonest.otrRets, List.getD_cons_succ, List.getD_cons_zero]
    rw [← ptr_add]
    congr 1
  · have := r 2 (by norm_num)
    rw [show 1598 + 4 * k + 2 = 1600 + 4 * k by omega] at this
    rw [this]
    rfl
  · have := r 3 (by norm_num)
    rw [show 1598 + 4 * k + 3 = 1601 + 4 * k by omega] at this
    rw [this]
    rfl

/-- `fps.take (n + 1)` ends with `fps[n]`. -/
theorem vt_take_getLastD {fps : List ℕ} {n : ℕ} (h : n < fps.length) :
    (fps.take (n + 1)).getLastD 0 = fps.getD n 0 := by
  have e : fps.take (n + 1) = fps.take n ++ [fps[n]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [e, List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some, List.getD_eq_getElem _ _ h]

/-- **The tail rounds' words**: round `k`'s two at `cur + 7 + 2k`. -/
theorem vtAB_cw (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 3) :
    ReadsAt rd (ptr (B.cur + 7 + 2 * k)) [(H.kidsIn0 B fs).c0 k, (H.kidsIn0 B fs).c2 k] := by
  have e : (H.kidsIn0 B fs).c0 k = H.bcW.getD (3 + 2 * k) 0 ∧
      (H.kidsIn0 B fs).c2 k = H.bcW.getD (4 + 2 * k) 0 := by
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
      match H.bcW, h.hbcW with
      | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
    simp only [VtKidsIn.c0, VtKidsIn.c2, VtHonest.kidsIn0, VtHonest.kidsIn, bcWs, hb]
    interval_cases k <;> exact ⟨rfl, rfl⟩
  rw [e.1, e.2, show B.cur + 7 + 2 * k = B.cur + (7 + 2 * k) by omega, ptr_add]
  intro j hj
  rw [loadHolds_mul_gen_pow]
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · simpa [show 7 + 2 * k + 0 = 4 + (3 + 2 * k) by omega] using M.bcWord h (i := 3 + 2 * k) (by omega)
  · simpa [show 7 + 2 * k + 1 = 4 + (4 + 2 * k) by omega] using M.bcWord h (i := 4 + 2 * k) (by omega)

/-- `bcRec`'s next claim, in the tail round's form. -/
theorem bcRec_succ_snd (S : Fs) (cl : E) (ws : List E) (j : ℕ) :
    (bcRec S cl ws (j + 1)).2 = ws.getD (2 * j) 0 + bcCh S cl ws j *
      ((bcRec S cl ws j).2 + (1 + bcCh S cl ws j) * ws.getD (2 * j + 1) 0) := by
  rw [tail_eval]; rfl

/-- **The share's values before the tail rounds**: the first round's run, cursor and claim, the slot
point's first word. -/
theorem vtAB_shareVals (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n 1595) = ptr (vtRunAt cert 1576 fp) ∧ σh (.n 1597) = ptr (B.cur + 7) ∧
      σh (.n 1594) = (H.bcR 1).2 ∧ σh (.n 1576) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧
      σh (.n 1607) = ptr B.cur * gen ^ 13 ∧ σh (.n 1610) = H.bv := by
  have hl : (H.args B).length = 18 := rfl
  obtain ⟨-, -, e1576, -⟩ := vtAB_share h hs hS₀ M
  have p1 : σh (.n 1) = ptr B.cur := vtAB_param (by norm_num)
  have g := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl 1635
    (.atom (.frameAddr (.n 1595) (vRun 1576 13))) (by decide +kernel)
  simp only [GoodS, fixNe, Good] at g
  have e1595 : σh (.n 1595) = ptr (vtRunAt cert 1576 fp) := by
    rw [g, vtWo_lt H B cert fs fp fps (by norm_num)]; exact (vtWb_frames H cert fs fp).1
  have e1597 : σh (.n 1597) = ptr (B.cur + 7) := by
    rw [vt_mulAt hl 1637 (d := 1597) (x := 1) (y := 1596) (by norm_num) (by norm_num) (by decide +kernel),
      vt_constAt hl 1636 (d := .n 1596) (e := word 128 0) (by decide +kernel), p1,
      show (128 : ℕ) = 2 ^ 7 by norm_num, word_two_pow (by norm_num), ← ptr_add]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  have rw' : ∀ i < 10, ∀ o, o = 4 + i → LoadHolds rd (σh (.n 1)) o (H.bcW.getD i 0) := fun i hi o ho ↦ by
    rw [p1, ho]; exact M.bcWord h hi
  have x5 := (vt_readAt hl 1611 (d := .n 1560) (p := .n 1) (off := 4) (by decide +kernel) (by decide +kernel)
    (rw' 0 (by norm_num) 4 rfl)).1
  have x6 := (vt_readAt hl 1615 (d := .n 1564) (p := .n 1) (off := 5) (by decide +kernel) (by decide +kernel)
    (rw' 1 (by norm_num) 5 rfl)).1
  have x7 := (vt_readAt hl 1619 (d := .n 1568) (p := .n 1) (off := 6) (by decide +kernel) (by decide +kernel)
    (rw' 2 (by norm_num) 6 rfl)).1
  have e1594 : σh (.n 1594) = (H.bcR 1).2 := by
    rw [vt_addAt hl 1634 (d := .n 1594) (x := .n 1567) (y := .n 1593) (by decide +kernel),
      vt_mulAt hl 1633 (d := 1593) (x := 1576) (y := 1592) (by norm_num) (by norm_num) (by decide +kernel),
      vt_addAt hl 1632 (d := .n 1592) (x := .n 1563) (y := .n 1591) (by decide +kernel),
      vt_mulAt hl 1631 (d := 1591) (x := 1590) (y := 1571) (by norm_num) (by norm_num) (by decide +kernel),
      vt_addAt hl 1630 (d := .n 1590) (x := .n 1589) (y := .n 1576) (by decide +kernel),
      vt_constAt hl 1629 (d := .n 1589) (e := word 1 0) (by decide +kernel), word_one,
      vt_copyAt hl 1614 (d := .n 1563) (x := .n 1560) (by decide +kernel),
      vt_copyAt hl 1618 (d := .n 1567) (x := .n 1564) (by decide +kernel),
      vt_copyAt hl 1622 (d := .n 1571) (x := .n 1568) (by decide +kernel), x5, x6, x7, e1576,
      VtHonest.bcR, bcRec_succ_snd]
    simp only [bcRec, VtHonest.share, bcWs, hb]
    rfl
  obtain ⟨-, t1, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  have e1607 : σh (.n 1607) = ptr B.cur * gen ^ 13 := by
    rw [show 1599 + 4 * 2 = 1607 from rfl] at t1
    rw [t1, ← ptr_add]
  have e1610 : σh (.n 1610) = H.bv := by
    refine (vt_readAt hl 1644 (d := .n 1610) (p := .n 1607) (off := 0) (by decide +kernel) (by decide +kernel) ?_).1
    rw [e1607, loadHolds_mul_gen_pow]
    exact M.bcWord h (i := 9) (by norm_num)
  exact ⟨e1595, e1597, e1594, e1576, e1607, e1610⟩

/-- **Each tail round's meaning**, from the run it absorbs from, its cursor and its claim. -/
theorem vtAB_round (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 3) {pf cur cl : E}
    (hpf : ReadsAt rd pf (cellsList ((H.kidsIn0 B fs).tailSC k).1)) (hcur : cur = ptr (B.cur + 7 + 2 * k))
    (hcl : cl = ((H.kidsIn0 B fs).tailSC k).2) :
    MeaningOpeningTailRound rd [pf, cur, cl, σh (.n 15)]
      [σh (.n (1598 + 4 * k)), σh (.n (1599 + 4 * k)), σh (.n (1600 + 4 * k)), σh (.n (1601 + 4 * k))] := by
  obtain ⟨t0, t1, t2, t3⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) hk
  refine vt_otr_meaning hpf (by rw [hcur]; exact vtAB_cw h M hk) (by rw [t0]; exact M.otr hk) ?_ t3 ?_
  · rw [t1, hcur, ← ptr_add]
    exact congrArg ptr (by omega)
  · rw [t2, t3, hcl]
    rfl

/-- The slot point: the share's challenge and the tail rounds'. -/
theorem vtAB_slots (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    vtBcPt σh = H.slots := by
  obtain ⟨-, -, -, e1576, -, -⟩ := vtAB_shareVals h hs hS₀ M
  have r := fun k (hk : k < 3) ↦ (vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp)
    (fps := fps) (rd := rd) hk).2.2.2
  have c := fun k ↦ vt_tail_ch H B fs k
  have e1 := (r 0 (by norm_num)).trans (c 0)
  have e2 := (r 1 (by norm_num)).trans (c 1)
  have e3 := (r 2 (by norm_num)).trans (c 2)
  simp only [vtBcPt]
  rw [e1576, show 1601 = 1601 + 4 * 0 from rfl, e1, show 1605 = 1601 + 4 * 1 from rfl, e2,
    show 1609 = 1601 + 4 * 2 from rfl, e3]
  rfl

set_option maxRecDepth 10000 in
/-- **The bus sides' hypotheses** on a memory holding `verify_tables`' words. -/
theorem vtAB_hyp (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    VtBHyp rd (vtWo H B cert fs fp fps) (H.args B)
      ⟨H.point, H.lm, H.rows, H.weights, H.xs4, H.bcW, H.values, H.bc⟩ := by
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  have A := vtP_hypA H B cert fs S₀ fp le_rfl h hs M.low M.linP hw
  obtain ⟨-, -, -, -, -, -, -, sPad, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  obtain ⟨-, -, -, hrun⟩ := vtAB_share h hs hS₀ M
  obtain ⟨e1595, e1597, e1594, -, e1607, e1610⟩ := vtAB_shareVals h hs hS₀ M
  have hslots := vtAB_slots h hs hS₀ M
  have lin : ∀ q ∈ (H.linL B).tail, ReadsAt rd (ptr q.1) q.2 := fun q hq ↦ M.linR (List.mem_cons_of_mem _ hq)
  obtain ⟨t0, -, t2, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 0) (by norm_num)
  obtain ⟨t0', t1', t2', -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 1) (by norm_num)
  obtain ⟨-, t1, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 0) (by norm_num)
  obtain ⟨-, -, t2'', -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  exact
    { A with
      hwl := hs.hwl
      hW := lin (B.fpw, H.weights) (by simp [VtHonest.linL])
      hll := hs.hll
      hleaves := lin (B.leaves, H.values) (by simp [VtHonest.linL])
      hcap := fun i hi ↦ ⟨_, M.fs0 (8 + i) (by simp [cellsList]; omega)⟩
      hfa := fun k hk ↦ by
        rw [e1595]
        have l := M.run1576 k (by simp [cellsList]; omega)
        have r := hrun k hk
        simp only [vRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
          Option.map_some, Option.getD_some] at r
        rw [r]
        convert l using 1
        interval_cases k <;> rfl
      hpt := by rw [hslots]; exact M.bcp
      hpw := sPad
      hT1 := vtAB_round h M (k := 0) (by norm_num) (by rw [e1595]; exact M.run1576) e1597 e1594
      hT2 := vtAB_round h M (k := 1) (by norm_num) (by rw [t0]; exact M.otr (k := 0) (by norm_num)) t1 t2
      hT3 := vtAB_round h M (k := 2) (by norm_num) (by rw [t0']; exact M.otr (k := 1) (by norm_num)) t1' t2'
      hacc := by
        rw [hslots, e1610, ← vt_bcReq h, show 1608 = 1600 + 4 * 2 from rfl, t2'', (vt_tail_bcR H B fs 3).1]
        rfl
      hc4 := e1607
      hbc := hs.hbc }

/-- **Statements `0 ..< 2312`.** -/
theorem vtAB_bus (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ s ∈ vtPre.take 2312, VSH (coreProgram.Rel rd) rd σh s := by
  have hw : ∀ i < 1598, vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨sV, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  have hB := (vtB_complete (vtAB_hyp h hs hS₀ M)).1
  have hall := forall_slice_join (a := 0) (l1 := 743) (l2 := 1569) sV (by simpa using hB)
  simpa using hall

/-- **The tail rounds' arguments** are their honest data. -/
theorem vtAB_tailArgs (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (hfl : 124 ≤ fps.length)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ k < 3, [σh (.n ([1595, 1598, 1602].getD k 0)), σh (.n ([1597, 1599, 1603].getD k 0)),
      σh (.n ([1594, 1600, 1604].getD k 0)), σh (.n 15)] =
    ((H.kidsIn0 B fs).otrK cert fp k).args (fps.take (122 + k)) := by
  obtain ⟨e1595, e1597, e1594, -, -, -⟩ := vtAB_shareVals h hs hS₀ M
  have p15 : σh (.n 15) = ptr B.sq * gen ^ winTabAt := vtAB_param (by norm_num)
  intro k hk
  interval_cases k
  · simp only [List.getD_cons_zero]
    rw [e1595, e1597, e1594, p15]
    rfl
  · obtain ⟨t0, t1, t2, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
      (rd := rd) (k := 0) (by norm_num)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [t0, t1, t2, p15]
    simp only [VtKidsIn.otrK, VtKidsIn.tailFs, vt_take_getLastD (fps := fps) (n := 122) (by omega)]
    rfl
  · obtain ⟨t0, t1, t2, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
      (rd := rd) (k := 1) (by norm_num)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [t0, t1, t2, p15]
    simp only [VtKidsIn.otrK, VtKidsIn.tailFs, vt_take_getLastD (fps := fps) (n := 123) (by omega)]
    rfl

end

end
end LeanVM.Guest.Functions.Tables
