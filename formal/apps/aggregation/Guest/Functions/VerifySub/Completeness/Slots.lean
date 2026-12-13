/-
  Guest.Functions.VerifySub.Completeness.Slots

  `verify_sub`'s frames match its slots on an honest child (`honQ`): `certify_placement`, `verify_tables`,
  `open_stacked` and `check_opening_terminal`.
-/

module

public import Guest.Functions.VerifySub.Completeness.Calls
public import Guest.Functions.VerifySub.Honest.Slots
import Guest.Functions.VerifySub.Honest.Runs

/-!
# The slots' frames

`VsSlotVals`: the body's values the slots' frames pass beyond `VsBodyVals`: the public input's digest halves
(the parameters `0` and `1`), the bus's `β` (`.n 589`), the window table's pointer (`.n 646`, `.n 2047`), the rate's
selector (`.n 66`), the stacked opening's target (`.n 2042`), the root's halves (`.n 280`, `.n 283`), its cursor
(`.n 2045`) and the batching challenge (`.n 1471`). `vs_frame3`, `vs_frame9`, `vs_frame14`, `vs_frame15`: the slots'
frames match `honQ`'s slots.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.KeccakHash Common.Parameters
open Iop
open Common

@[expose] public section

/-- **The body's values the slots' frames pass**, beyond `VsBodyVals`. -/
structure VsSlotVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (σ : Val) : Prop where
  pi0 : σ (.n 0) = (digestHalves (Node.statementDigest iv c.statement)).1
  pi1 : σ (.n 1) = (digestHalves (Node.statementDigest iv c.statement)).2
  beta : σ (.n 589) = S.wb.2
  tab646 : σ (.n 646) = ptr sqE * gen ^ winTabAt
  rate : σ (.n 66) = Whir.rateSel S.rate
  target : σ (.n 2042) = S.target
  root0 : σ (.n 280) = (digestHalves S.root).1
  root1 : σ (.n 283) = (digestHalves S.root).2
  osCur : σ (.n 2045) = ptr (S.cW bs)
  tab2047 : σ (.n 2047) = ptr sqE * gen ^ winTabAt
  lam : σ (.n 1471) = S.lam

/-- A callee's result names a run at its result `j`: that result is the pointer `stAt` gives. -/
theorem stAt_spec {o : List E × Main.Layout} {j q : ℕ} {ws : List E} (h1 : o.1.getD j 0 = ptr q)
    (h2 : (q, ws) ∈ o.2) : o.1.getD j 0 = ptr (stAt o j) := by
  have h : ∃ q ws, o.1.getD j 0 = ptr q ∧ (q, ws) ∈ o.2 := ⟨q, ws, h1, h2⟩
  unfold stAt
  split
  · next h' => exact (Classical.choose_spec h').choose_spec.1
  · next h' => exact absurd h h'

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)} {σ : Val}
variable (V : VsFrameVals S bs sqE a outs σ) (ho : OutsOk (kidsAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs) outs)
  (hlen : outs.length = 16)
include V ho hlen

omit V ho hlen in
theorem vs_openName {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : vsOpenNames.getD (m - 20) 0 = Whir.openName m := by
  interval_cases m <;> rfl

theorem vs_frame3 : FrameOk σ (vsFrame σ 3) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3)
    (outs.getD 3 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3 =
      ⟨fn_idx% «certify_placement», true, [ptr (vb bs 4), ptr sqE],
        Tables.cpLin S.logMem S.hs (vb bs 4) sqE, Tables.cpOut S.logMem S.hs⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 3) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨_, _, _, _, _, hq, -⟩ := hO
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 3 (by norm_num) (by rw [hq]; simp [vsRetVarsV])
  show [σ (.n 83), σ (.n 4)] = [ptr (vb bs 4), ptr sqE]
  rw [vs_al S V (i := 4) (n := 83) (by norm_num) rfl, V.sqE4]

theorem vs_frame9 (hbl : bytecode.length = 2 ^ 23) (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 9) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 9) (outs.getD 9 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 9 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 9)),
        S.H.linLAt (S.vtB bs sqE (outs.take 9)) (S.gkSt (outs.take 9)), S.H.vtOut (S.vtB bs sqE (outs.take 9))⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : S.H.vtOut (S.vtB bs sqE (outs.take 9)) (outs.getD 9 ([], [])).1 (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q9, hq9, -⟩ := hO
  have e8 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 8).taken = true := by rw [vs_kidAt_take]; rfl
  have hG : Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
      (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 8) (by norm_num) e8; rw [vs_kidAt_take] at h; exact h
  obtain ⟨q, b, S', hcap, hq, hqm, hbm⟩ := hG
  have hr8 := V.ret 8 (by norm_num) (by rw [hq]; rfl)
  rw [hq] at hr8
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons.injEq] at hr8
  obtain ⟨r605, r606, r607, -⟩ := hr8
  have hg : ChildSegs.gkRes (outs.take 9) = outs.getD 8 ([], []) := vs_take_getDV outs (by norm_num)
  have hst : ofK (addressOfIndex q) = ptr (S.gkRun (outs.take 9)).1 := by
    have h := (S.gkRun_spec hcap (by rw [hg, hq]; rfl) (by rw [hg]; exact hqm)).1
    rw [hg, hq] at h; exact h
  have hlv : ofK (addressOfIndex b) = ptr (S.leavesB (outs.take 9)) := by
    have h : ∃ b', (ChildSegs.gkRes (outs.take 9)).1.getD 2 0 = ptr b' ∧
        (b', S.rG.2.2) ∈ (ChildSegs.gkRes (outs.take 9)).2 := ⟨b, by rw [hg, hq]; rfl, by rw [hg]; exact hbm⟩
    unfold ChildSegs.leavesB
    split
    · next h' => rw [← (Classical.choose_spec h').1, hg, hq]; rfl
    · next h' => exact absurd h h'
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 9 (by norm_num) (by rw [hq9]; simp [vsRetVarsV])
  show [σ (.n 605), σ (.n 606), σ (.n 0), σ (.n 1), σ (.n 266), σ (.n 265), σ (.n 71), σ (.n 26), σ (.n 4),
    σ (.n 388), σ (.n 589), σ (.n 6), σ (.n 608), σ (.n 609), σ (.n 607), σ (.n 646), σ (.n 644), σ (.n 25)] = _
  rw [r605, r606, r607, W.pi0, W.pi1, vs_al S V (i := 5) (n := 266) (by norm_num) rfl, V.depth,
    vs_al S V (i := 3) (n := 71) (by norm_num) rfl, vs_al S V (i := 2) (n := 26) (by norm_num) rfl, V.sqE4,
    vs_al S V (i := 8) (n := 388) (by norm_num) rfl, W.beta, vs_al S V (i := 0) (n := 6) (by norm_num) rfl,
    vs_al S V (i := 9) (n := 608) (by norm_num) rfl, vs_al S V (i := 10) (n := 609) (by norm_num) rfl, W.tab646,
    vs_al S V (i := 11) (n := 644) (by norm_num) rfl, vs_al S V (i := 1) (n := 25) (by norm_num) rfl, hst, hlv,
    ptr_mul_gen, ← (S.gkr_inv hbl).2.2.1]
  rfl

theorem vs_frame14 (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 14) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 14) (outs.getD 14 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 14 =
      ⟨Whir.openName S.μs, true,
        [Whir.rateSel S.rate, ptr a.2.2, S.target, (digestHalves S.root).1, (digestHalves S.root).2,
          gen ^ Tables.stackTotal S.kappas, ptr (S.cW bs), ptr sqE * gen ^ winTabAt, ptr sqE],
        [(a.2.2, cellsList S.s7.perm), (S.cW bs, S.xsW), (sqE, expTabAllWords)], OsOut S.μs S.w⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : OsOut S.μs S.w (outs.getD 14 ([], [])).1 (outs.getD 14 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 14) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨b, b1, hr, -⟩ := hO
  have h20 : 20 ≤ S.μs := S.hmu20
  have h30 : S.μs ≤ 30 := S.hmu30
  refine frameOk_of rfl ek ?_ rfl (fun _ ↦ ?_) fun _ ↦ V.ret 14 (by norm_num) (by rw [hr]; simp [vsRetVarsV])
  · show vsOpenNames.getD (logG (σ (.n 290))) 0 = Whir.openName S.μs
    rw [V.spfSel, logG_gen_pow (by omega)]
    exact vs_openName h20 h30
  · show [σ (.n 66), σ (.n 2043), σ (.n 2042), σ (.n 280), σ (.n 283), σ (.n 286), σ (.n 2045), σ (.n 2047),
      σ (.n 4)] = _
    rw [W.rate, V.run3, W.target, W.root0, W.root1, V.stack, W.osCur, W.tab2047, V.sqE4]

open Classical in
theorem vs_frame15 (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 15) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 15) (outs.getD 15 ([], [])) := by
  have e1 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 1).taken = true := by rw [vs_kidAt_take]; rfl
  have e3 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3).taken = true := by rw [vs_kidAt_take]; rfl
  have e4 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 4).taken = true := by rw [vs_kidAt_take]; rfl
  have e9 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 9).taken = true := by rw [vs_kidAt_take]; rfl
  have e14 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 14).taken = true := by rw [vs_kidAt_take]; rfl
  have hR1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 1) (by norm_num) e1; rw [vs_kidAt_take] at h; exact h
  have hC : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 3) (by norm_num) e3; rw [vs_kidAt_take] at h; exact h
  have hR4 : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1
      (outs.getD 4 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 4) (by norm_num) e4; rw [vs_kidAt_take] at h; exact h
  have hV : S.H.vtOut (S.vtB bs sqE (outs.take 9)) (outs.getD 9 ([], [])).1 (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) e9; rw [vs_kidAt_take] at h; exact h
  have hO : OsOut S.μs S.w (outs.getD 14 ([], [])).1 (outs.getD 14 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 14) (by norm_num) e14; rw [vs_kidAt_take] at h; exact h
  have hT : S.termOk (outs.take 15) := by
    unfold ChildSegs.termOk ChildSegs.cpRes ChildSegs.osRes
    rw [vs_take_getDV outs (show 3 < 15 by norm_num), vs_take_getDV outs (show 14 < 15 by norm_num)]
    exact ⟨hC, hO⟩
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 15 =
      ⟨fn_idx% «check_opening_terminal», decide (S.termOk (outs.take 15)),
        termArgs (ChildSegs.termB bs sqE (outs.take 15)) S.H.rm (gen ^ S.d) (gen ^ S.nT) (gen ^ S.logMem)
          (gen ^ S.τ) S.lam S.w.inner S.w.residual S.w.target (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))),
        if S.termOk (outs.take 15) then (ChildSegs.cpRes (outs.take 15)).2 ++
          (ChildSegs.osRes (outs.take 15)).2 ++ S.termLin bs sqE else [],
        Returns []⟩ := by
    rw [vs_kidAt_take]; rfl
  have e15 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 15).taken = true := by
    rw [ek]; exact decide_eq_true hT
  have hR15 : Returns [] (outs.getD 15 ([], [])).1 (outs.getD 15 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 15) (by norm_num) e15; rw [ek] at h; exact h
  obtain ⟨_, _, _, _, e294, hc, hcL⟩ := hC
  obtain ⟨b, b1, hor, hoL⟩ := hO
  obtain ⟨q9, hq9, -⟩ := hV
  have r1 := V.ret 1 (by norm_num) (by rw [hR1.1]; simp [vsRetVarsV])
  have r3 := V.ret 3 (by norm_num) (by rw [hc]; simp [vsRetVarsV])
  have r4 := V.ret 4 (by norm_num) (by rw [hR4.1]; simp [vsRetVarsV])
  have r9 := V.ret 9 (by norm_num) (by rw [hq9]; simp [vsRetVarsV])
  have r14 := V.ret 14 (by norm_num) (by rw [hor]; simp [vsRetVarsV])
  rw [hR1.1] at r1
  rw [hc] at r3
  rw [hR4.1] at r4
  rw [hq9] at r9
  rw [hor] at r14
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons.injEq] at r1 r3 r4 r9 r14
  obtain ⟨r72, -⟩ := r1
  obtain ⟨-, r287, -⟩ := r3
  obtain ⟨r288, -⟩ := r4
  obtain ⟨-, -, r649, -, r651, -⟩ := r9
  obtain ⟨r2048, r2049, r2050, r2051, r2052, -⟩ := r14
  have hb : ChildSegs.termBs (outs.take 15) = (e294, b, b1) := by
    unfold ChildSegs.termBs ChildSegs.cpRes ChildSegs.osRes
    rw [vs_take_getDV outs (show 3 < 15 by norm_num), vs_take_getDV outs (show 14 < 15 by norm_num), hcL, hoL]
    rfl
  refine frameOk_of rfl ek rfl (decide_eq_true hT).symm (fun _ ↦ ?_) fun _ ↦ V.ret 15 (by norm_num)
    (by rw [hR15.1]; simp [vsRetVarsV])
  show [σ (.n 4), σ (.n 266), σ (.n 608), σ (.n 651), σ (.n 265), σ (.n 649), σ (.n 72), σ (.n 653), σ (.n 83),
    σ (.n 1471), σ (.n 287), σ (.n 654), σ (.n 957), σ (.n 2049), σ (.n 2050), σ (.n 2051), σ (.n 2052),
    σ (.n 2048), σ (.n 369), σ (.n 288)] = _
  rw [V.sqE4, vs_al S V (i := 5) (n := 266) (by norm_num) rfl, vs_al S V (i := 9) (n := 608) (by norm_num) rfl,
    r651, V.depth, r649, r72, V.tau, vs_al S V (i := 4) (n := 83) (by norm_num) rfl, W.lam, r287,
    vs_al S V (i := 12) (n := 654) (by norm_num) rfl, vs_al S V (i := 17) (n := 957) (by norm_num) rfl, r2049,
    r2050, r2051, r2052, r2048, vs_al S V (i := 6) (n := 369) (by norm_num) rfl, r288]
  simp only [termArgs, ChildSegs.termB, hb]
  rfl

/-- **The slots' frames match `honQ`'s slots** (`VsSlotsHon.frames`). -/
theorem vs_slotFrames (hbl : bytecode.length = 2 ^ 23) (W : VsSlotVals S bs sqE σ) :
    ∀ j ∈ [3, 9, 14, 15], FrameOk σ (vsFrame σ j) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs j)
      (outs.getD j ([], [])) := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact vs_frame3 S V ho hlen
  · exact vs_frame9 S V ho hlen hbl W
  · exact vs_frame14 S V ho hlen W
  · exact vs_frame15 S V ho hlen W

end

end
end LeanVM.Guest.Functions.VerifySub
