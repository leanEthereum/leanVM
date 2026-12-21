/-
  LeanVM.Guest.B1.Tables.VtC.ABS

  `verify_tables`' statements `0 ..< 2312` on a memory holding its words, at the oracle's valuation:
  the prefix, the bytecode share and its tail rounds, the bus sides.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ABDefs
import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.B1.KeccakGkr.LoopRuns
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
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

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut ptr_add)

@[expose] public section

/-- A run of a state's cells holds its capacity. -/
theorem vt_capAt_cells {rd : Reader} {p : E} {S : KeccakState} (h : ReadsAt rd p (cellsList S)) :
    CapAt rd p (capOf S) := by
  have hp := (stateAt_of_readsAt h).ptrOf
  refine ⟨by simp [capOf], fun j hj ↦ ?_⟩
  have l := h (8 + j) (by simp [cellsList]; omega)
  rw [hp.2 j hj _ l] at l
  refine ⟨l, ?_⟩
  interval_cases j
  exacts [cellsOfState_limb2 S false 8, cellsOfState_limb2 S false 9, cellsOfState_limb2 S false 10,
    cellsOfState_limb2 S false 11, cellsOfState_limb2 S false 12]

/-- **A tail round's meaning** on the run it absorbs from, its two words and the run it returns. -/
theorem vt_otr_meaning {rd : Reader} {pfs cur claim p cur' claim' r c0 c2 : E} {S : KeccakState}
    (hS : ReadsAt rd pfs (cellsList S)) (hc : ReadsAt rd cur [c0, c2])
    (hp : ReadsAt rd p (cellsList (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state)))
    (h1 : cur' = cur * gen ^ 2) (hr : r = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1)
    (h2 : claim' = c0 + r * (claim + (1 + r) * c2)) :
    MeaningPlainRound rd [pfs, cur, claim] [p, cur', claim', r] := by
  have e := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  refine ⟨c0, c2, hc, capOf S, vt_capAt_cells hS, ?_⟩
  dsimp only
  rw [e]
  exact ⟨p, stateAt_of_readsAt hp, by rw [h1, h2, hr]⟩

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

theorem VtMem.cur (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr B.cur) (H.xs5 ++ H.bcW ++ H.xsR ++ H.sentW) :=
  M.linR (q := (B.cur, H.curW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem VtMem.fs0 (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.fsE) (cellsList S₀) :=
  M.linR (q := (B.fsE, cellsList S₀)) (by simp [VtHonest.linLAt])

theorem VtMem.bcp (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.bcp) H.slots :=
  M.linR (q := (B.bcp, H.slots)) (by simp [VtHonest.linLAt, VtHonest.linL])

/-- The bytecode share's words, at the cursor. -/
theorem VtMem.bcWord (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {i : ℕ} (hi : i < 10) :
    LoadHolds rd (ptr B.cur) (5 + i) (H.bcW.getD i 0) := by
  have m := (readsAt_append.mp (readsAt_append.mp M.cur).1).1
  have := m (5 + i) (by simp [h.hx5, h.hbcW]; omega)
  rw [List.getElem_append_right (by simp [h.hx5])] at this
  simp only [h.hx5, Nat.add_sub_cancel_left] at this
  rw [List.getD_eq_getElem _ _ (by rw [h.hbcW]; exact hi)]
  exact this

theorem vtAB_param {i : ℕ} (hi : i < 17) : σh (.n i) = (H.args B).getD i 0 := vt_param rfl hi

set_option maxRecDepth 20000 in
/-- **Statements `0 ..< vtFreshEnd`**, the share's second permutation's run and its challenge. -/
theorem vtAB_share (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ vtPre.take vtFreshEnd, VSH (coreProgram.Rel rd) rd σh s) ∧ VtHS 0 vtFreshEnd rd σh ∧
      σh (.n (val% «verify_tables» "challenge@1")) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧
      RunOf σh (vRun (val% «verify_tables» "nxt[0]@2") 13) (H.bcR 1).1.state := by
  have hl : (H.args B).length = 17 := rfl
  have hw : ∀ i < (val% «verify_tables» "bfs0@1"), vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  have P0 := vtP_holds H B cert fs S₀ fp le_rfl h hs M.low M.linP hw
  have m0 := M.fs0
  have p0 : σh (.n (val% «verify_tables» "sp@1")) = ptr B.fsE := vtAB_param (by norm_num)
  have p1 : σh (.n (val% «verify_tables» "cursor@1")) = ptr B.cur := vtAB_param (by norm_num)
  -- the first permutation's outputs are `KECCAK` cells
  have hP : VtHS 0 (pos% «verify_tables» "selector_sums[2]") rd σh := VtHS.of_vsh (by simpa using P0)
  have ka := hP.atomAt (pos% «verify_tables» "nxt[0]@1") (.keccak ([.n (val% «verify_tables» "rate[0]@1"), .n (val% «verify_tables» "rate[1]@1"),
      .n (val% «verify_tables» "rate[2]@1"), .n (val% «verify_tables» "rate[3]@1"),
      .n (val% «verify_tables» "rate[4]@1"), .n (val% «verify_tables» "rate[5]@1"),
      .n (val% «verify_tables» "rate[6]@1"), .n (val% «verify_tables» "rate[7]@1"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0"),
    .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]")] ++ zeroSlots vtZ)
            (vRun (val% «verify_tables» "nxt[0]@1") 13) fsFlags) (by decide +kernel)
  have hst : ∀ k < 5, (σh (.n ((val% «verify_tables» "nxt[8]@1") + k))).limb 2 = 0 := fun k hk ↦ by
    have := (keccakHolds_fs.mp ka.2.2).2.2 ⟨8 + k, by omega⟩
    simp only [vRun, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show 8 + k < 13 by omega), Option.map_some, Option.getD_some, Function.comp_apply] at this
    rw [show (val% «verify_tables» "nxt[8]@1") + k = (val% «verify_tables» "nxt[0]@1") + (8 + k) by omega, this]
    exact cellsOfState_limb2 _ _ _
  have hcur8 : ∀ i < 8,
      LoadHolds rd (σh (.n (val% «verify_tables» "cursor@1"))) i ((H.xs5 ++ H.bcW).getD i 0) := fun i hi ↦ by
    have m := (readsAt_append.mp (readsAt_append.mp M.cur).1).1
    rw [p1, List.getD_eq_getElem _ _ (by simp [h.hx5, h.hbcW]; omega)]
    exact m i (by simp [h.hx5, h.hbcW]; omega)
  have S1 := vtB_share0 (rd := rd) (w := vtWo H B cert fs fp fps) hl hcur8 hst
  have hall := forall_slice_join (a := 0) (l1 := (pos% «verify_tables» "selector_sums[2]")) (l2 := vtFreshEnd - (pos% «verify_tables» "selector_sums[2]")) (by simpa using P0) S1
  have hS : VtHS 0 vtFreshEnd rd σh := VtHS.of_vsh (by simpa using hall)
  have hcur : ReadsAt rd (σh (.n (val% «verify_tables» "cursor@1"))) (H.xs5 ++ H.bcW) := by
    rw [p1]; exact (readsAt_append.mp (readsAt_append.mp M.cur).1).1
  obtain ⟨ech, hrun, -⟩ := vt_share_run h.toR hS hS₀ (by rw [p0]; exact (stateAt_of_readsAt m0).ptrOf) hcur
  exact ⟨by simpa using hall, hS, ech, hrun⟩

/-- The tail rounds' returns: the oracle's. -/
theorem vtAB_otrRet {k c : ℕ} (hk : k < 3) (hc : c < 4) :
    σh (.n ((val% «verify_tables» "bfs0@1") + 4 * k + c)) = (H.otrRets B fs cert (fps.getD (123 + k) 0) k).getD c 0 := by
  have hl : (H.args B).length = 17 := rfl
  have g1 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl (pos% «verify_tables» "bfs0@1")
    (.call fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@1~4"), .n (val% «verify_tables» "bfs0@1~6"), .n (val% «verify_tables» "bc_claim@1")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")])
    (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl (pos% «verify_tables» "bfs0@2")
    (.call fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")])
    (by decide +kernel)
  have g3 := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl (pos% «verify_tables» "bfs0@3")
    (.call fn_idx% «plain_round» [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")])
    (by decide +kernel)
  simp only [GoodS, fixNe] at g1 g2 g3
  have e : σh (.n ((val% «verify_tables» "bfs0@1") + 4 * k + c)) = vtWo H B cert fs fp fps ((val% «verify_tables» "bfs0@1") + 4 * k + c) := by
    interval_cases k <;> interval_cases c
    all_goals first
      | exact g1 _ (by decide) | exact g2 _ (by decide) | exact g3 _ (by decide)
  rw [e]
  have e2 := congrArg (fun l ↦ l.getD c 0) (vtWo_otr H B cert fs fp fps hk)
  rw [← e2, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- The tail rounds' returns, by kind. -/
theorem vtAB_otrVals {k : ℕ} (hk : k < 3) :
    σh (.n ((val% «verify_tables» "bfs0@1") + 4 * k)) = ptr (fps.getD (123 + k) 0 + cert fn_idx% «plain_round» (.n 31)) ∧
      σh (.n ((val% «verify_tables» "bfs0@1") + 1 + 4 * k)) = ptr (B.cur + 8 + 2 * (k + 1)) ∧
      σh (.n ((val% «verify_tables» "bfs0@1") + 2 + 4 * k)) = ((H.kidsIn0 B fs).tailSC (k + 1)).2 ∧
      σh (.n ((val% «verify_tables» "bfs0@1") + 3 + 4 * k)) = ((H.kidsIn0 B fs).tailSq k).1 := by
  have r := fun c (hc : c < 4) ↦ vtAB_otrRet (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) hk hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [VtHonest.otrRets] using r 0 (by norm_num)
  · have := r 1 (by norm_num)
    rw [show (val% «verify_tables» "bfs0@1") + 4 * k + 1 = (val% «verify_tables» "bfs0@1") + 1 + 4 * k by omega] at this
    rw [this]
    simp only [VtHonest.otrRets, List.getD_cons_succ, List.getD_cons_zero]
    rw [← ptr_add]
    congr 1
  · have := r 2 (by norm_num)
    rw [show (val% «verify_tables» "bfs0@1") + 4 * k + 2 = (val% «verify_tables» "bfs0@1") + 2 + 4 * k by omega] at this
    rw [this]
    rfl
  · have := r 3 (by norm_num)
    rw [show (val% «verify_tables» "bfs0@1") + 4 * k + 3 = (val% «verify_tables» "bfs0@1") + 3 + 4 * k by omega] at this
    rw [this]
    rfl

/-- `fps.take (n + 1)` ends with `fps[n]`. -/
theorem vt_take_getLastD {fps : List ℕ} {n : ℕ} (h : n < fps.length) :
    (fps.take (n + 1)).getLastD 0 = fps.getD n 0 := by
  have e : fps.take (n + 1) = fps.take n ++ [fps[n]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [e, List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some, List.getD_eq_getElem _ _ h]

/-- **The tail rounds' words**: round `k`'s two at `cur + 8 + 2k`. -/
theorem vtAB_cw (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 3) :
    ReadsAt rd (ptr (B.cur + 8 + 2 * k)) [(H.kidsIn0 B fs).c0 k, (H.kidsIn0 B fs).c2 k] := by
  have e : (H.kidsIn0 B fs).c0 k = H.bcW.getD (3 + 2 * k) 0 ∧
      (H.kidsIn0 B fs).c2 k = H.bcW.getD (4 + 2 * k) 0 := by
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
      match H.bcW, h.hbcW with
      | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
    simp only [VtKidsIn.c0, VtKidsIn.c2, VtHonest.kidsIn0, VtHonest.kidsIn, bcWs, hb]
    interval_cases k <;> exact ⟨rfl, rfl⟩
  rw [e.1, e.2, show B.cur + 8 + 2 * k = B.cur + (8 + 2 * k) by omega, ptr_add]
  intro j hj
  rw [loadHolds_mul_gen_pow]
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j
  · simpa [show 8 + 2 * k + 0 = 5 + (3 + 2 * k) by omega] using M.bcWord h (i := 3 + 2 * k) (by omega)
  · simpa [show 8 + 2 * k + 1 = 5 + (4 + 2 * k) by omega] using M.bcWord h (i := 4 + 2 * k) (by omega)

/-- `bcRec`'s next claim, in the tail round's form. -/
theorem bcRec_succ_snd (S : Fs) (cl : E) (ws : List E) (j : ℕ) :
    (bcRec S cl ws (j + 1)).2 = ws.getD (2 * j) 0 + bcCh S cl ws j *
      ((bcRec S cl ws j).2 + (1 + bcCh S cl ws j) * ws.getD (2 * j + 1) 0) := by
  rw [plain_eval]; rfl

/-- **The share's values before the tail rounds**: the first round's run, cursor and claim, the slot
point's first word. -/
theorem vtAB_shareVals (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n (val% «verify_tables» "bfs0@1~4")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) ∧ σh (.n (val% «verify_tables» "bfs0@1~6")) = ptr (B.cur + 8) ∧
      σh (.n (val% «verify_tables» "bc_claim@1")) = (H.bcR 1).2 ∧
      σh (.n (val% «verify_tables» "challenge@1")) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧
      σh (.n (val% «verify_tables» "cursor@4")) = ptr B.cur * gen ^ 14 ∧ σh (.n (val% «verify_tables» "x@9")) = H.bv := by
  have hl : (H.args B).length = 17 := rfl
  obtain ⟨-, -, ech, -⟩ := vtAB_share h hs hS₀ M
  have p1 : σh (.n 1) = ptr B.cur := vtAB_param (by norm_num)
  have g := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl (pos% «verify_tables» "bfs0@1~4")
    (.atom (.frameAddr (.n (val% «verify_tables» "bfs0@1~4")) (vRun (val% «verify_tables» "nxt[0]@2") 13))) (by decide +kernel)
  simp only [GoodS, fixNe, Good] at g
  have e1647 : σh (.n (val% «verify_tables» "bfs0@1~4")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) := by
    rw [g, vtWo_lt H B cert fs fp fps (by norm_num)]; exact (vtWb_frames H cert fs fp).1
  have e1649 : σh (.n (val% «verify_tables» "bfs0@1~6")) = ptr (B.cur + 8) := by
    rw [vt_mulAt hl (pos% «verify_tables» "bfs0@1~6") (d := (val% «verify_tables» "bfs0@1~6")) (x := (val% «verify_tables» "cursor@1")) (y := (val% «verify_tables» "bfs0@1~5")) (by norm_num) (by norm_num) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "bfs0@1~5") (d := .n (val% «verify_tables» "bfs0@1~5")) (e := word 256 0) (by decide +kernel), p1,
      show (256 : ℕ) = 2 ^ 8 by norm_num, word_two_pow (by norm_num), ← ptr_add]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  have rw' : ∀ i < 10, ∀ o, o = 5 + i → LoadHolds rd (σh (.n 1)) o (H.bcW.getD i 0) := fun i hi o ho ↦ by
    rw [p1, ho]; exact M.bcWord h hi
  have x6 := (vt_readAt hl (pos% «verify_tables» "x@6") (d := .n (val% «verify_tables» "x@6")) (p := .n 1) (off := 5) (by decide +kernel) (by decide +kernel)
    (rw' 0 (by norm_num) 5 rfl)).1
  have x7 := (vt_readAt hl (pos% «verify_tables» "x@7") (d := .n (val% «verify_tables» "x@7")) (p := .n 1) (off := 6) (by decide +kernel) (by decide +kernel)
    (rw' 1 (by norm_num) 6 rfl)).1
  have x8 := (vt_readAt hl (pos% «verify_tables» "x@8") (d := .n (val% «verify_tables» "x@8")) (p := .n 1) (off := 7) (by decide +kernel) (by decide +kernel)
    (rw' 2 (by norm_num) 7 rfl)).1
  have e1646 : σh (.n (val% «verify_tables» "bc_claim@1")) = (H.bcR 1).2 := by
    rw [vt_addAt hl (pos% «verify_tables» "bc_claim@1") (d := .n (val% «verify_tables» "bc_claim@1")) (x := .n (val% «verify_tables» "bc_msg[1]")) (y := .n (val% «verify_tables» "bc_claim@1~4")) (by decide +kernel),
      vt_mulAt hl (pos% «verify_tables» "bc_claim@1~4") (d := (val% «verify_tables» "bc_claim@1~4")) (x := (val% «verify_tables» "challenge@1")) (y := (val% «verify_tables» "bc_claim@1~3")) (by norm_num) (by norm_num) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "bc_claim@1~3") (d := .n (val% «verify_tables» "bc_claim@1~3")) (x := .n (val% «verify_tables» "bc_msg[0]")) (y := .n (val% «verify_tables» "bc_claim@1~2")) (by decide +kernel),
      vt_mulAt hl (pos% «verify_tables» "bc_claim@1~2") (d := (val% «verify_tables» "bc_claim@1~2")) (x := (val% «verify_tables» "bc_claim@1~1")) (y := (val% «verify_tables» "bc_msg[2]")) (by norm_num) (by norm_num) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "bc_claim@1~1") (d := .n (val% «verify_tables» "bc_claim@1~1")) (x := .n (val% «verify_tables» "bc_claim@1~0")) (y := .n (val% «verify_tables» "challenge@1")) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "bc_claim@1~0") (d := .n (val% «verify_tables» "bc_claim@1~0")) (e := word 1 0) (by decide +kernel), word_one,
      vt_copyAt hl (pos% «verify_tables» "bc_msg[1]") (d := .n (val% «verify_tables» "bc_msg[1]")) (x := .n (val% «verify_tables» "x@7")) (by decide +kernel),
      vt_copyAt hl (pos% «verify_tables» "bc_msg[0]") (d := .n (val% «verify_tables» "bc_msg[0]")) (x := .n (val% «verify_tables» "x@6")) (by decide +kernel),
      vt_copyAt hl (pos% «verify_tables» "bc_msg[2]") (d := .n (val% «verify_tables» "bc_msg[2]")) (x := .n (val% «verify_tables» "x@8")) (by decide +kernel), x6, x7, x8, ech,
      VtHonest.bcR, bcRec_succ_snd]
    simp only [bcRec, VtHonest.share, bcWs, hb]
    rfl
  obtain ⟨-, t1, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  have e1659 : σh (.n (val% «verify_tables» "cursor@4")) = ptr B.cur * gen ^ 14 := by
    rw [show (val% «verify_tables» "cursor@2") + 4 * 2 = (val% «verify_tables» "cursor@4") from rfl] at t1
    rw [t1, ← ptr_add]
  have e1662 : σh (.n (val% «verify_tables» "x@9")) = H.bv := by
    refine (vt_readAt hl (pos% «verify_tables» "x@9") (d := .n (val% «verify_tables» "x@9")) (p := .n (val% «verify_tables» "cursor@4")) (off := 0) (by decide +kernel) (by decide +kernel) ?_).1
    rw [e1659, loadHolds_mul_gen_pow]
    exact M.bcWord h (i := 9) (by norm_num)
  exact ⟨e1647, e1649, e1646, ech, e1659, e1662⟩

/-- **Each tail round's meaning**, from the run it absorbs from, its cursor and its claim. -/
theorem vtAB_round (h : H.Ok) (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 3) {pf cur cl : E}
    (hpf : ReadsAt rd pf (cellsList ((H.kidsIn0 B fs).tailSC k).1)) (hcur : cur = ptr (B.cur + 8 + 2 * k))
    (hcl : cl = ((H.kidsIn0 B fs).tailSC k).2) :
    MeaningPlainRound rd [pf, cur, cl]
      [σh (.n ((val% «verify_tables» "bfs0@1") + 4 * k)), σh (.n ((val% «verify_tables» "bfs0@1") + 1 + 4 * k)), σh (.n ((val% «verify_tables» "bfs0@1") + 2 + 4 * k)), σh (.n ((val% «verify_tables» "bfs0@1") + 3 + 4 * k))] := by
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
  obtain ⟨-, -, -, ech, -, -⟩ := vtAB_shareVals h hs hS₀ M
  have r := fun k (hk : k < 3) ↦ (vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp)
    (fps := fps) (rd := rd) hk).2.2.2
  have c := fun k ↦ vt_tail_ch H B fs k
  have e1 := (r 0 (by norm_num)).trans (c 0)
  have e2 := (r 1 (by norm_num)).trans (c 1)
  have e3 := (r 2 (by norm_num)).trans (c 2)
  simp only [vtBcPt]
  rw [ech, show (val% «verify_tables» "bc_r@1") = (val% «verify_tables» "bc_r@1") + 4 * 0 from rfl, e1, show (val% «verify_tables» "bc_r@2") = (val% «verify_tables» "bc_r@1") + 4 * 1 from rfl, e2,
    show (val% «verify_tables» "bc_r@3") = (val% «verify_tables» "bc_r@1") + 4 * 2 from rfl, e3]
  rfl

set_option maxRecDepth 10000 in
/-- **The bus sides' hypotheses** on a memory holding `verify_tables`' words. -/
theorem vtAB_hyp (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    VtBHyp rd (vtWo H B cert fs fp fps) (H.args B)
      ⟨H.point, H.lm, H.rows, H.weights, H.xs5, H.bcW, H.values, H.bc⟩ := by
  have hw : ∀ i < (val% «verify_tables» "bfs0@1"), vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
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
      hcap := fun i hi ↦ ⟨_, M.fs0 (8 + i) (by simp [cellsList]; omega), by
        interval_cases i
        exacts [cellsOfState_limb2 S₀ false 8, cellsOfState_limb2 S₀ false 9, cellsOfState_limb2 S₀ false 10,
          cellsOfState_limb2 S₀ false 11, cellsOfState_limb2 S₀ false 12]⟩
      hfa := fun k hk ↦ by
        rw [e1595]
        have l := M.runBc k (by simp [cellsList]; omega)
        have r := hrun k hk
        simp only [vRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
          Option.map_some, Option.getD_some] at r
        rw [r]
        convert l using 1
        interval_cases k <;> rfl
      hpt := by rw [hslots]; exact M.bcp
      hpw := sPad
      hT1 := vtAB_round h M (k := 0) (by norm_num) (by rw [e1595]; exact M.runBc) e1597 e1594
      hT2 := vtAB_round h M (k := 1) (by norm_num) (by rw [t0]; exact M.otr (k := 0) (by norm_num)) t1 t2
      hT3 := vtAB_round h M (k := 2) (by norm_num) (by rw [t0']; exact M.otr (k := 1) (by norm_num)) t1' t2'
      hacc := by
        rw [hslots, e1610, ← vt_bcReq h, show (val% «verify_tables» "bc_claim@4") = (val% «verify_tables» "bc_claim@2") + 4 * 2 from rfl, t2'', (vt_tail_bcR H B fs 3).1]
        rfl
      hc4 := e1607
      hbc := hs.hbc }

/-- **Statements `0 ..< g_zc_n`.** -/
theorem vtAB_bus (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ s ∈ vtPre.take (pos% «verify_tables» "g_zc_n"), VSH (coreProgram.Rel rd) rd σh s := by
  have hw : ∀ i < (val% «verify_tables» "bfs0@1"), vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨sV, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  have hB := (vtB_complete (vtAB_hyp h hs hS₀ M)).1
  have hall := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "block_index_mle")
    (l2 := span% «verify_tables» "block_index_mle" "g_zc_n") sV (by simpa using hB)
  simpa using hall

/-- **The tail rounds' arguments** are their honest data. -/
theorem vtAB_tailArgs (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (hfl : 125 ≤ fps.length)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    ∀ k < 3, [σh (.n ([(val% «verify_tables» "bfs0@1~4"), (val% «verify_tables» "bfs0@1"), (val% «verify_tables» "bfs0@2")].getD k 0)), σh (.n ([(val% «verify_tables» "bfs0@1~6"), (val% «verify_tables» "cursor@2"), (val% «verify_tables» "cursor@3")].getD k 0)),
      σh (.n ([(val% «verify_tables» "bc_claim@1"), (val% «verify_tables» "bc_claim@2"), (val% «verify_tables» "bc_claim@3")].getD k 0))] =
    ((H.kidsIn0 B fs).otrK cert fp k).args (fps.take (123 + k)) := by
  obtain ⟨e1595, e1597, e1594, -, -, -⟩ := vtAB_shareVals h hs hS₀ M
  intro k hk
  interval_cases k
  · simp only [List.getD_cons_zero]
    rw [e1595, e1597, e1594]
    rfl
  · obtain ⟨t0, t1, t2, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
      (rd := rd) (k := 0) (by norm_num)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [t0, t1, t2]
    simp only [VtKidsIn.otrK, VtKidsIn.tailFs, vt_take_getLastD (fps := fps) (n := 123) (by omega)]
    rfl
  · obtain ⟨t0, t1, t2, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
      (rd := rd) (k := 1) (by norm_num)
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [t0, t1, t2]
    simp only [VtKidsIn.otrK, VtKidsIn.tailFs, vt_take_getLastD (fps := fps) (n := 124) (by omega)]
    rfl

end

end
end LeanVM.Guest.B1.Tables
