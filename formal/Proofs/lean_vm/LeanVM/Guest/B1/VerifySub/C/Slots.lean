/-
  LeanVM.Guest.B1.VerifySub.C.Slots

  `verify_sub`'s frames match its slots on an honest child (`honQ`): `certify_placement`, `verify_tables`,
  `open_stacked` and `check_opening_terminal`.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Calls
public import LeanVM.Guest.B1.VerifySub.H.Slots
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The slots' frames

`VsSlotVals`: the body's values the slots' frames pass beyond `VsBodyVals`: the public input's
digest halves (the parameters `pi_0` and `pi_1`), the bus's `β` (`challenge@6`), the window table's
pointer (`sumcheck_target~3`), the rate's selector (`rate_sel`), the stacked opening's target
(`batch_target`), the root's halves (`x@9`, `x@10`), its cursor (`cursor@3`) and the batching
challenge (`challenge@22`). `vs_frame3`, `vs_frame7`, `vs_frame12`, `vs_frame13`: the slots' frames
match `honQ`'s slots.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **The body's values the slots' frames pass**, beyond `VsBodyVals`. -/
structure VsSlotVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (σ : Val) : Prop where
  pi0 : σ (.n (val% «verify_sub» "pi_0")) = (digestHalves (Node.statementDigest iv c.statement)).1
  pi1 : σ (.n (val% «verify_sub» "pi_1")) = (digestHalves (Node.statementDigest iv c.statement)).2
  beta : σ (.n (val% «verify_sub» "challenge@6")) = S.wb.2
  rate : σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel S.rate
  target : σ (.n (val% «verify_sub» "batch_target")) = S.target
  root0 : σ (.n (val% «verify_sub» "x@9")) = (digestHalves S.root).1
  root1 : σ (.n (val% «verify_sub» "x@10")) = (digestHalves S.root).2
  osCur : σ (.n (val% «verify_sub» "cursor@3")) = ptr (S.cW bs)
  tabs : σ (.n (val% «verify_sub» "sumcheck_target~3")) = ptr sqE * gen ^ winTabAt
  lam : σ (.n (val% «verify_sub» "challenge@22")) = S.lam
  fpw : σ (.n (val% «verify_sub» "fs0@3~7")) = σ (.n (val% «verify_sub» "fp_tree")) * gen ^ (2 ^ busBits - 2)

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
  (hlen : outs.length = 14)
include V ho hlen

omit V ho hlen in
theorem vs_openName {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 32) : vsOpenNames.getD (m - 20) 0 = Whir.openName m := by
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
  show [σ (.n (val% «verify_sub» "kappa_base")), σ (.n (val% «verify_sub» "g_squares"))] = [ptr (vb bs 4), ptr sqE]
  rw [vs_al S V (i := 4) (n := val% «verify_sub» "kappa_base") (by norm_num) rfl, V.sqE4]

theorem vs_frame7 (hbl : bytecode.length = 2 ^ 23) (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 7) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7) (outs.getD 7 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 7)),
        S.H.linLAt (S.vtB bs sqE (outs.take 7)) (S.gkSt (outs.take 7)), S.H.vtOut (S.vtB bs sqE (outs.take 7))⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : S.H.vtOut (S.vtB bs sqE (outs.take 7)) (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨q9, hq9, -⟩ := hO
  have e6 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 6).taken = true := by rw [vs_kidAt_take]; rfl
  have hG : Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
      (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 6) (by norm_num) e6; rw [vs_kidAt_take] at h; exact h
  obtain ⟨q, b, S', hcap, hq, hqm, hbm⟩ := hG
  have hr6 := V.ret 6 (by norm_num) (by rw [hq]; rfl)
  rw [hq] at hr6
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons.injEq] at hr6
  obtain ⟨r524, r525, r526, -⟩ := hr6
  have hg : ChildSegs.gkRes (outs.take 7) = outs.getD 6 ([], []) := vs_take_getDV outs (by norm_num)
  have hst : ofK (addressOfIndex q) = ptr (S.gkRun (outs.take 7)).1 := by
    have h := (S.gkRun_spec hcap (by rw [hg, hq]; rfl) (by rw [hg]; exact hqm)).1
    rw [hg, hq] at h; exact h
  have hlv : ofK (addressOfIndex b) = ptr (S.leavesB (outs.take 7)) := by
    have h : ∃ b', (ChildSegs.gkRes (outs.take 7)).1.getD 2 0 = ptr b' ∧
        (b', S.rG.2.2) ∈ (ChildSegs.gkRes (outs.take 7)).2 := ⟨b, by rw [hg, hq]; rfl, by rw [hg]; exact hbm⟩
    unfold ChildSegs.leavesB
    split
    · next h' => rw [← (Classical.choose_spec h').1, hg, hq]; rfl
    · next h' => exact absurd h h'
  refine frameOk_of rfl ek rfl rfl (fun _ ↦ ?_) fun _ ↦ V.ret 7 (by norm_num) (by rw [hq9]; simp [vsRetVarsV])
  show [σ (.n (val% «verify_sub» "fs0@2")), σ (.n (val% «verify_sub» "cursor@1")),
    σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1")),
    σ (.n (val% «verify_sub» "zeta")), σ (.n (val% «verify_sub» "g_bus_mu")),
    σ (.n (val% «verify_sub» "dims_g")), σ (.n (val% «verify_sub» "table_rows")),
    σ (.n (val% «verify_sub» "g_squares")),
    σ (.n (val% «verify_sub» "fs0@3~7")), σ (.n (val% «verify_sub» "challenge@6")),
    σ (.n (val% «verify_sub» "claim_pool")), σ (.n (val% «verify_sub» "chi")),
    σ (.n (val% «verify_sub» "idx_tab")), σ (.n (val% «verify_sub» "gkr_leaves")),
    σ (.n (val% «verify_sub» "stream"))] = _
  rw [r524, r525, r526, W.pi0, W.pi1, vs_al S V (i := 5) (n := val% «verify_sub» "zeta") (by norm_num) rfl, V.depth,
    vs_al S V (i := 3) (n := val% «verify_sub» "dims_g") (by norm_num) rfl,
    vs_al S V (i := 2) (n := val% «verify_sub» "table_rows") (by norm_num) rfl, V.sqE4,
    W.fpw, vs_al S V (i := 8) (n := val% «verify_sub» "fp_tree") (by norm_num) rfl, W.beta,
    vs_al S V (i := 0) (n := val% «verify_sub» "claim_pool") (by norm_num) rfl,
    vs_al S V (i := 9) (n := val% «verify_sub» "chi") (by norm_num) rfl,
    vs_al S V (i := 10) (n := val% «verify_sub» "idx_tab") (by norm_num) rfl,
    vs_al S V (i := 1) (n := val% «verify_sub» "stream") (by norm_num) rfl, hst, hlv,
    ptr_mul_gen, ← (S.gkr_inv hbl).2.2.1, ← ptr_add]
  rfl

theorem vs_frame12 (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 12) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 12) (outs.getD 12 ([], [])) := by
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 12 =
      ⟨Whir.openName S.μs, true,
        [Whir.rateSel S.rate, ptr a.2.2, S.target, (digestHalves S.root).1, (digestHalves S.root).2,
          gen ^ Tables.stackTotal S.kappas, ptr (S.cW bs), ptr sqE * gen ^ winTabAt, ptr sqE],
        [(a.2.2, cellsList S.s7.perm), (S.cW bs, S.xsW), (sqE, expTabAllWords)], OsOut S.μs S.w⟩ := by
    rw [vs_kidAt_take]; rfl
  have hO : OsOut S.μs S.w (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 12) (by norm_num) (by rw [ek]); rw [ek] at h; exact h
  obtain ⟨b, b1, hr, -⟩ := hO
  have h20 : 20 ≤ S.μs := S.hmu20
  have h30 : S.μs ≤ 32 := S.hmu32
  refine frameOk_of rfl ek ?_ rfl (fun _ ↦ ?_) fun _ ↦ V.ret 12 (by norm_num) (by rw [hr]; simp [vsRetVarsV])
  · show vsOpenNames.getD (logG (σ (.n (val% «verify_sub» "size_sel")))) 0 = Whir.openName S.μs
    rw [V.spfSel, logG_gen_pow (by omega)]
    exact vs_openName h20 h30
  · show [σ (.n (val% «verify_sub» "rate_sel")), σ (.n (val% «verify_sub» "sumcheck_target~1")),
      σ (.n (val% «verify_sub» "batch_target")), σ (.n (val% «verify_sub» "x@9")),
      σ (.n (val% «verify_sub» "x@10")), σ (.n (val% «verify_sub» "g_total")),
      σ (.n (val% «verify_sub» "cursor@3")), σ (.n (val% «verify_sub» "sumcheck_target~3")),
      σ (.n (val% «verify_sub» "g_squares"))] = _
    rw [W.rate, V.run3, W.target, W.root0, W.root1, V.stack, W.osCur, W.tabs, V.sqE4]

open Classical in
theorem vs_frame13 (W : VsSlotVals S bs sqE σ) :
    FrameOk σ (vsFrame σ 13) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 13) (outs.getD 13 ([], [])) := by
  have e1 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 1).taken = true := by rw [vs_kidAt_take]; rfl
  have e3 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3).taken = true := by rw [vs_kidAt_take]; rfl
  have e4 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 4).taken = true := by rw [vs_kidAt_take]; rfl
  have e7 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7).taken = true := by rw [vs_kidAt_take]; rfl
  have e12 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 12).taken = true := by rw [vs_kidAt_take]; rfl
  have hR1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 1) (by norm_num) e1; rw [vs_kidAt_take] at h; exact h
  have hC : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 3) (by norm_num) e3; rw [vs_kidAt_take] at h; exact h
  have hR4 : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1
      (outs.getD 4 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 4) (by norm_num) e4; rw [vs_kidAt_take] at h; exact h
  have hV : S.H.vtOut (S.vtB bs sqE (outs.take 7)) (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) e7; rw [vs_kidAt_take] at h; exact h
  have hO : OsOut S.μs S.w (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 12) (by norm_num) e12; rw [vs_kidAt_take] at h; exact h
  have hT : S.termOk (outs.take 13) := by
    unfold ChildSegs.termOk ChildSegs.cpRes ChildSegs.osRes
    rw [vs_take_getDV outs (show 3 < 13 by norm_num), vs_take_getDV outs (show 12 < 13 by norm_num)]
    exact ⟨hC, hO⟩
  have ek : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 13 =
      ⟨fn_idx% «check_opening_terminal», decide (S.termOk (outs.take 13)),
        termArgs (ChildSegs.termB bs sqE (outs.take 13)) S.H.rm (gen ^ S.d) (gen ^ S.nT) (gen ^ S.logMem)
          (gen ^ S.τ) S.lam S.w.inner S.w.residual S.w.target (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))),
        if S.termOk (outs.take 13) then (ChildSegs.cpRes (outs.take 13)).2 ++
          (ChildSegs.osRes (outs.take 13)).2 ++ S.termLin bs sqE else [],
        Returns []⟩ := by
    rw [vs_kidAt_take]; rfl
  have e13 : (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 13).taken = true := by
    rw [ek]; exact decide_eq_true hT
  have hR13 : Returns [] (outs.getD 13 ([], [])).1 (outs.getD 13 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 13) (by norm_num) e13; rw [ek] at h; exact h
  obtain ⟨_, _, _, _, e294, hc, hcL⟩ := hC
  obtain ⟨b, b1, hor, hoL⟩ := hO
  obtain ⟨q9, hq9, -⟩ := hV
  have r1 := V.ret 1 (by norm_num) (by rw [hR1.1]; simp [vsRetVarsV])
  have r3 := V.ret 3 (by norm_num) (by rw [hc]; simp [vsRetVarsV])
  have r4 := V.ret 4 (by norm_num) (by rw [hR4.1]; simp [vsRetVarsV])
  have r9 := V.ret 7 (by norm_num) (by rw [hq9]; simp [vsRetVarsV])
  have r14 := V.ret 12 (by norm_num) (by rw [hor]; simp [vsRetVarsV])
  rw [hR1.1] at r1
  rw [hc] at r3
  rw [hR4.1] at r4
  rw [hq9] at r9
  rw [hor] at r14
  simp only [vsNsV, vsRetVarsV, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
    List.cons.injEq] at r1 r3 r4 r9 r14
  obtain ⟨r120, -⟩ := r1
  obtain ⟨-, r338, -⟩ := r3
  obtain ⟨r339, -⟩ := r4
  obtain ⟨-, -, r567, -, r569, -⟩ := r9
  obtain ⟨r1980, r1981, r1982, r1983, r1984, -⟩ := r14
  have hb : ChildSegs.termBs (outs.take 13) = (e294, b, b1) := by
    unfold ChildSegs.termBs ChildSegs.cpRes ChildSegs.osRes
    rw [vs_take_getDV outs (show 3 < 13 by norm_num), vs_take_getDV outs (show 12 < 13 by norm_num), hcL, hoL]
    rfl
  refine frameOk_of rfl ek rfl (decide_eq_true hT).symm (fun _ ↦ ?_) fun _ ↦ V.ret 13 (by norm_num)
    (by rw [hR13.1]; simp [vsRetVarsV])
  show [σ (.n (val% «verify_sub» "g_squares")), σ (.n (val% «verify_sub» "zeta")),
    σ (.n (val% «verify_sub» "chi")), σ (.n (val% «verify_sub» "rm")),
    σ (.n (val% «verify_sub» "g_bus_mu")), σ (.n (val% «verify_sub» "g_zc_n")),
    σ (.n (val% «verify_sub» "g_log_mem")), σ (.n (val% «verify_sub» "tau_keccak_g")),
    σ (.n (val% «verify_sub» "kappa_base")),
    σ (.n (val% «verify_sub» "challenge@22")), σ (.n (val% «verify_sub» "col_offsets")),
    σ (.n (val% «verify_sub» "z_vals")), σ (.n (val% «verify_sub» "c_table")),
    σ (.n (val% «verify_sub» "point")), σ (.n (val% «verify_sub» "point1")),
    σ (.n (val% «verify_sub» "inner_total")), σ (.n (val% «verify_sub» "yr_at_tail")),
    σ (.n (val% «verify_sub» "sumcheck_target")), σ (.n (val% «verify_sub» "ood_z")),
    σ (.n (val% «verify_sub» "gmv"))] = _
  rw [V.sqE4, vs_al S V (i := 5) (n := val% «verify_sub» "zeta") (by norm_num) rfl,
    vs_al S V (i := 9) (n := val% «verify_sub» "chi") (by norm_num) rfl,
    r569, V.depth, r567, r120, V.tau,
    vs_al S V (i := 4) (n := val% «verify_sub» "kappa_base") (by norm_num) rfl, W.lam, r338,
    vs_al S V (i := 11) (n := val% «verify_sub» "z_vals") (by norm_num) rfl,
    vs_al S V (i := 16) (n := val% «verify_sub» "c_table") (by norm_num) rfl, r1981,
    r1982, r1983, r1984, r1980, vs_al S V (i := 6) (n := val% «verify_sub» "ood_z") (by norm_num) rfl, r339]
  simp only [termArgs, ChildSegs.termB, hb]
  rfl

/-- **The slots' frames match `honQ`'s slots** (`VsSlotsHon.frames`). -/
theorem vs_slotFrames (hbl : bytecode.length = 2 ^ 23) (W : VsSlotVals S bs sqE σ) :
    ∀ j ∈ [3, 7, 12, 13], FrameOk σ (vsFrame σ j) (kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs j)
      (outs.getD j ([], [])) := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact vs_frame3 S V ho hlen
  · exact vs_frame7 S V ho hlen hbl W
  · exact vs_frame12 S V ho hlen W
  · exact vs_frame13 S V ho hlen W

end

end
end LeanVM.Guest.B1.VerifySub
