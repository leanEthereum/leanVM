/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLayer

  **Part G of `verify_keccak`, the loop's head** (labels 564 to 626): `verify_layer` at step `s`, its `Err` to label
  670, or its new claim staged at `0x180 .. 0x1b8` and the old claim's three buffers freed (each only when its
  capacity is nonzero), back to the latch (541).

  ## Main definitions

  * `P572`: label 572, the call returned
  * `Hd`, `D593`, `D603`, `D615`: the frees' cuts, the old claim's buffers still to free

  ## Main results

  * `post564`, `b564`: labels 564 to 571
  * `post572`, `b572`: labels 572 to 592
  * `hd_free`, `k593`, `k603`, `k615`: the three frees, labels 593 to 626
  * `layer_proof`: `LayerGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLatch

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **`Lp` kept** where its slots below `0x128` and its blocks' words are. -/
theorem Lp.keep {X : Ctx} (G : Geo X) {V : Vals} {bS bL bF : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Lp X V bS bL bF r M) (hFr : Fr X r' M')
    (sk : ∀ o, o + 8 ≤ 0x128 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (nB : ∀ c ∈ bL ++ bF, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → M'.getMem x = M.getMem x)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h27 : r' .x27 = r .x27) :
    Lp X V bS bL bF r' M' := by
  obtain ⟨-, ⟨sh0, sh1⟩, ⟨s60, s48⟩, ⟨s50, s88⟩, ⟨hBS, s58, s78⟩, -, s80, s40, hEVL, hcF, s70, s100, hSz,
    e22, e23, e24, e27⟩ := h
  have hsp := G.sp
  have hEVL' : EVecAtH M' (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num)
  have hcF' := claim_move (a' := X.at_ 0xd0) hcF (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  exact ⟨hFr, ⟨(sk 0x90 (by norm_num)).trans sh0, (sk 0x98 (by norm_num)).trans sh1⟩,
    ⟨(sk 0x60 (by norm_num)).trans s60, (sk 0x48 (by norm_num)).trans s48⟩,
    ⟨(sk 0x50 (by norm_num)).trans s50, (sk 0x88 (by norm_num)).trans s88⟩,
    ⟨by rw [sk 0x68 (by norm_num)]; exact hBS, (sk 0x58 (by norm_num)).trans s58, (sk 0x78 (by norm_num)).trans s78⟩,
    instH_of G hFr.2.2.2.1, (sk 0x80 (by norm_num)).trans s80, (sk 0x40 (by norm_num)).trans s40, hEVL', hcF',
    by rw [sk 0x70 (by norm_num), sk 0x108 (by norm_num)]; exact s70, (sk 0x100 (by norm_num)).trans s100, hSz,
    h22.trans e22, h23.trans e23, h24.trans e24, by rw [h27, e27, sk 0xc0 (by norm_num)]⟩

/-! ## Labels 564 to 571: `verify_layer` at step `s` -/

/-- **Label 572, `verify_layer` at step `s` returned**: label 564's facts but the heap and the transcript; where the
Model has a value, its claim in the result's slot `0x5c0` (`bN`, new), the transcript at its state; where it has
none, `Err`'s niche there, the Model's `none` without a panic. -/
def P572 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, Lp X V bS bL bF r M ∧ 1 ≤ s ∧ s < 12 ∧ RunL X V s ts ∧
    Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts ∧
    KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ r .x18 = BitVec.ofNat 64 s ∧
    r .x8 = M.getMem (X.at_ 0x130) ∧ r .x26 = M.getMem (X.at_ 0x128) ∧ r .x19 = X.at_ 0x140 ∧
    r .x21 = X.at_ 0x5d8 ∧
    match (Model.verifyLayerRust X.shape s V.cl).run ts with
    | some (c', t') => ∃ bN, Heap X (bN ++ bC ++ bF ++ bL ++ bS) (vkSL (s + 1) X.ls) M ∧ Tr X t' M ∧
        M.getMem (X.at_ 0x5c0) ≠ errTag ∧ KeccakClaimAtH M (X.at_ 0x5c0) c' bN
    | none => Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ M.getMem (X.at_ 0x5c0) = errTag ∧
        ¬ VerifyLayer.vlFail X.shape s V.cl ts

/-- `verify_layer`'s budget at step `s`: `vlP` at `log_steps` and the point's length. -/
theorem vlPR564 {X : Ctx} {V : Vals} {M : MachineState} {bC : List Hole} {regs : Reg → Word}
    (hsz : Sized X.ls V.cl) (h88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls)
    (hcl : KeccakClaimAtH M (X.at_ 0x128) V.cl bC)
    (h12 : regs .x12 = M.getMem (X.at_ 0x88)) (h15 : regs .x15 = X.at_ 0x128) :
    VerifyLayer.vlPR regs M = VerifyLayer.vlP X.ls (X.ls - 3) := by
  unfold VerifyLayer.vlPR
  have hlt : X.ls < 2 ^ 64 := (X.regs .x12).isLt
  have e1 : (regs .x12).toNat = X.ls := by rw [h12, h88, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have e2 : regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) = X.at_ 0x150 := by
    rw [h15]; exact Drops.at_add 0x128 40
  obtain ⟨bm, bp, bw, -, -, hEVP, -, -⟩ := hcl
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, -⟩ := hEVP
  have hlen' : M.getMem (X.at_ 0x150) = BitVec.ofNat 64 V.cl.point.length := by
    rw [Drops.at_add, Drops.at_add, List.length_map] at hlen; exact hlen
  rw [e1, e2, hlen', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsz.1; omega), hsz.1]

/-- The shapes' `require`, from the layers' run. -/
theorem RunL.req {X : Ctx} {V : Vals} {s : Nat} {ts : Model.TState} (G : Geo X) (h : RunL X V s ts) : ReqOk X :=
  let ⟨_, h4, _⟩ := h; (Run4.facts G h4).1

/-- **Label 572 from `verify_layer`'s return**: label 564's state, the callee's frame, heap post and Model post. -/
theorem post564 {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts : Model.TState} {r r' regs : Reg → Word}
    {M m1 : MachineState} {bS bL bF bC : List Hole} {h' : LHeap} {live' : List Hole}
    (hLp : Lp X V bS bL bF r M) (hH : Heap X (bC ++ bF ++ bL ++ bS) (vkSL s X.ls) M) (hs1 : 1 ≤ s) (hs12 : s < 12)
    (hRL : RunL X V s ts) (hTr : Tr X ts M)
    (hK : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (hcC : KeccakClaimAtH M (X.at_ 0x128) V.cl bC) (h8 : r .x8 = M.getMem (X.at_ 0x130))
    (h26 : r .x26 = M.getMem (X.at_ 0x128)) (h19 : r .x19 = X.at_ 0x140) (h21 : r .x21 = X.at_ 0x5d8)
    (hk : FrameW (VW X (bC ++ bF ++ bL ++ bS ++ X.live)) M m1) (hc : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkSL s X.ls) (VerifyLayer.vlP X.ls (X.ls - 3)) live')
    (hm : VerifyLayer.VlPost X.env ts X.bs X.shape s V.cl (bC ++ bF ++ bL ++ bS ++ X.live) []
      (X.τ + vkSL s X.ls) regs M r' m1 live')
    (hx10 : regs .x10 = X.at_ 0x5c0) (hx11 : regs .x11 = X.tr)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e18 : r' .x18 = BitVec.ofNat 64 s) (e19 : r' .x19 = r .x19)
    (e21 : r' .x21 = r .x21) (e22 : r' .x22 = X.tr) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = 12#64)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : P572 X V s ts r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hFr' : Fr X r' m1 := vw_fr G (fun b hb => List.mem_append_right _ hb) hLp.1 hk hc e2
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hbh : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0x5c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => hk _ (vw_slot G ho (.inl h))
  have nB : ∀ c ∈ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      m1.getMem x = M.getMem x :=
    fun c hc x h1 h2 => hk x (vw_blk G hc (hbh c hc) x h1 (by simpa only [Hole.stop] using h2))
  have hLp' := Lp.keep G hLp hFr' (fun o ho => sk o (by omega) (by omega))
    (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; rcases hc with h | h <;> simp [h]))
    (e22.trans hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm) e23 (e24.trans hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm) e27
  have hcC' : KeccakClaimAtH m1 (X.at_ 0x128) V.cl bC :=
    claim_keep' G hcC (by norm_num) hk (fun j hj => vw_slot G (by omega) (by omega))
      fun c hc x h1 h2 => vw_blk G (by simp [hc]) (hbh c (by simp [hc])) x h1 (by simpa only [Hole.stop] using h2)
  refine ⟨bS, bL, bF, bC, hLp', hs1, hs12, hRL, hK, hcC', e18, by rw [e8, h8, sk 0x130 (by norm_num) (by norm_num)],
    by rw [e26, h26, sk 0x128 (by norm_num) (by norm_num)], e19.trans h19, e21.trans h21, ?_⟩
  unfold VerifyLayer.VlPost at hm
  rw [hx10, hx11] at hm
  have f1 : vkSL (s + 1) X.ls = vkSL s X.ls + VerifyLayer.vlP X.ls (X.ls - 3) := vkSL_succ X.ls hs12
  have f2 := vkSL_le (s + 1) X.ls
  rcases hrun : (Model.verifyLayerRust X.shape s V.cl).run ts with _ | ⟨c', t'⟩ <;> rw [hrun] at hm
  · obtain ⟨h0, hp, hnf⟩ := hm
    exact ⟨(heap_call_none G hH hA' hr hp hk).mono (by omega), h0, hnf⟩
  · obtain ⟨h0, ⟨bufs, hp, hfr, hcl2, h8'⟩, hT', hq'⟩ := hm
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr.2⟩, h0, by
      simpa only [GenF.Layouts.ResultKeccakClaim.Ok.f0, BitVec.add_zero] using hcl2⟩
    rw [f1]; simpa only [List.append_assoc] using heap_call G hH hA' hr hp hfr h8' hk

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 564 to 571**: `verify_layer` at step `s`; to its return (`P572`). -/
theorem b564 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C564 X V s ts r M) (k : ∀ r' M', P572 X V s ts r' M' → AtO p i Q ret X.top rest 1144 r' M') :
    AtO p i Q ret X.top rest 1128 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, hLp, hH, hs1, hs12, hRL, hTr, hK, hcC, h18, h8, h26, h19, h21⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, hown, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hV := F.hV
  have hFr := hLp.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.verifyLayer ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have h22 : r .x22 = X.tr := hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h24 : r .x24 = 12#64 := hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsz : Sized X.ls V.cl := hLp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls := hLp.2.2.2.1.2
  have hl := X.env.layout
  have hal := F.al
  have hq := RunL.req G hRL
  have hlsb := ls_le G hq
  have hd : X.shape = ⟨X.ls, 12⟩ := shape_eq (Ctx.depth12 hFr.1)
  have hts : True → TranscSlotPre X.env (bC ++ bF ++ bL ++ bS ++ X.live) X.bs X.sp X.tr (X.sp + 1472#64) 88
      ts M := fun _ => tslotK G hTr
    (live := bC ++ bF ++ bL ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0) (n := 88)
    (by norm_num) (by norm_num) (by norm_num)
  have hro := fun (_ : True) => readOk_frame G (o := 0x128) (k := 88) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hwin
  have hPR := fun (regs : Reg → Word) (h12 : regs .x12 = M.getMem (X.at_ 0x88)) (h15 : regs .x15 = X.at_ 0x128) =>
    vlPR564 (regs := regs) hsz h88 hcC h12 h15
  have hR := And.intro h2 (And.intro h18 (And.intro h22 h24))
  replace G : True → Geo X := fun _ => G
  replace hLp : True → Lp X V bS bL bF r M := fun _ => hLp
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X ts M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bC ++ bF ++ bL ++ bS ++ X.live) := fun _ => hat
  replace hH0 : True → Heap X (bC ++ bF ++ bL ++ bS) (vkSL s X.ls) M := fun _ => hH0
  replace hcC : True → KeccakClaimAtH M (X.at_ 0x128) V.cl bC := fun _ => hcC
  replace hown := fun (_ : True) => hown
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1144] with [hL] using [hV ts X.bs X.shape s V.cl bC
    (bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkSL s X.ls)]
  · exact (hFr trivial).2.2.2.2.1
  · exact (hts trivial).1
  · have h := (hts trivial).2.1.1
    with_reducible exact h
  · simpa only [ReadOk, proofAddr, GenF.Layouts.Transcript.proof] using (hts trivial).2.1.2.2.1
  · have h := (hts trivial).2.1.2.2.2
    with_reducible exact h
  · exact (hts trivial).2.2.1
  · have h := (hts trivial).2.2.2.1
    unfold proofAddr at h
    exact h
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · have h := (hts trivial).2.2.2.2.2.2.2.2.2
    with_reducible exact h
  · exact hro trivial
  · have t : (X.sp + 296#64).toNat = X.sp.toNat + 296 := (G trivial).at (by omega)
    have := (G trivial).hi
    have := (G trivial).sp
    simp only [GenF.Layouts.KeccakClaim.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · have h := hcC trivial
    unfold KeccakClaimAtH Ctx.at_ at h
    with_reducible exact h
  · intro b hb
    simp [hb]
  · intro b hb
    exact ((hH0 trivial).2.2.1 b (by simp [hb])).2.2
  · intro b hb
    obtain ⟨h1, h2, -⟩ := allocAt_block (hat trivial)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    have hst := X.env.stat_le_stack
    have := tr_ge (G trivial)
    have := (G trivial).sp
    have := (G trivial).lo
    have := (G trivial).hi
    unfold Apart
    left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hd]
    exact h88
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hd]
  · rw [hd]; exact (by decide : (12 : Nat) ≤ 24)
  · rw [hd]; exact hs12
  · rw [hd]; exact hq.2.2
  · have := hsz.1
    rw [hd]; dsimp only; omega
  · have := hsz.1
    have := hq.2.2
    rw [hd]; dsimp only; omega
  · obtain ⟨⟨h, ha, hh⟩, -⟩ := hH0 trivial
    refine ⟨h, ?_, fun b hb => absurd hb List.not_mem_nil, hh⟩
    with_reducible exact ha
  · intro fr st r' m' hs hacc
    rw [hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)] at hs
    exact hst fr st r' m' ⟨hs.1, stop_step (G trivial) hq hs12 (by rw [hd]; exact hs12) hK hs.2⟩ hacc
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [hPR _ (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)] at hr
    exact k _ _ (post564 (G trivial) (hLp trivial) (hH0 trivial) hs1 hs12 hRL (hTr trivial) hK (hcC trivial) h8
      h26 h19 h21 (fun x hx => hret1_14 x fun hw => hx (vw_of (G trivial)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hw))
      hret1_17 hA' hr hm (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-- **The transcript kept by a step** at `sp`: it is above the frame, off the static data and the heap. -/
theorem tr_keep_step {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {lv : List Hole} (hlv : ∀ b ∈ X.live, b ∈ lv)
    {t : Model.TState} {M M' : MachineState} (hT : Tr X t M) (hk : FrameW (StepW X.env lv X.sp) M M') :
    Tr X t M' := by
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hstk := DG.stk
  have hs := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have hs' : Rv64mc.Spec.Transcript.SpongeAt M' X.tr t.sponge :=
    hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      simp only [Layouts.Sponge.byteSize] at h2
      refine hk x fun h => ?_
      rcases DG.stepW h with h | h | h <;> omega
  exact tr_gen G DG.hae hT hk (fun a h => .inl (h.mono hlv (by omega))) hs'

/-! ## The new claim staged, the old claim's buffers left to free -/

/-- **The head after the call, `s` steps done**: label 541's facts but the old claim's blocks `bO` still in use. -/
def Hd (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (bO : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ bS bL bF bm bp bw, Lp X V bS bL bF r M ∧ Heap X (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS) (vkSL s X.ls) M ∧
    2 ≤ s ∧ s ≤ 12 ∧ RunL X V s ts ∧ Tr X ts M ∧
    Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts ∧
    EVecW M (r .x20) (r .x9) (r .x25) V.cl.mu bm ∧
    EVecAtH M (X.at_ 0x180) (V.cl.point.map Model.limbs) bp ∧
    EVecAtH M (X.at_ 0x198) (V.cl.weights.map Model.limbs) bw ∧
    EAtH M (X.at_ 0x1b0) (Model.limbs V.cl.value) ∧ r .x18 = BitVec.ofNat 64 (s - 1) ∧
    r .x19 = X.at_ 0x140 ∧ r .x21 = X.at_ 0x5d8

theorem c541_of {X : Ctx} {V : Vals} {s : Nat} {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (h : Hd X V s ts [] r M) : C541 X V s ts r M := by
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, rest⟩ := h
  exact ⟨bS, bL, bF, bm, bp, bw, hLp, by simpa using hH, rest⟩

/-- `Lp` with another current claim of the same shape. -/
theorem Lp.cl {X : Ctx} {V : Vals} {bS bL bF : List Hole} {r : Reg → Word} {M : MachineState} {c : KeccakClaim}
    (h : Lp X V bS bL bF r M) (hc : Sized X.ls c) : Lp X { V with cl := c } bS bL bF r M := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -, a14, a15, a16, a17⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hc, a14, a15, a16, a17⟩

/-- **`Hd` reads `x2`, `x9`, `x18` to `x25`, `x27`.** -/
theorem Hd.regs {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts : Model.TState} {bO : List Hole}
    {r r' : Reg → Word} {M : MachineState} (h : Hd X V s ts bO r M) (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9)
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (h27 : r' .x27 = r .x27) : Hd X V s ts bO r' M := by
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, a1, a2, a3, a4, a5, hmu, a6, a7, a8, e18, e19, e21⟩ := h
  have hFr : Fr X r' M := ⟨hLp.1.1, h2, hLp.1.2.2⟩
  refine ⟨bS, bL, bF, bm, bp, bw, Lp.keep G hLp hFr (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) h22 h23 h24 h27, hH,
    a1, a2, a3, a4, a5, by rw [h20, h9, h25]; exact hmu, a6, a7, a8, h18.trans e18, h19.trans e19, h21.trans e21⟩

/-- **One free of the old claim's buffers**: from `Hd` with `blk` among the old claim's blocks first, the site's
`deallocate` frame and post at `m1` and the `used` store, `Hd` without `blk`, and a step's frame. -/
theorem hd_free {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {s : Nat} {ts : Model.TState}
    {bS bL bF bm bp bw bO : List Hole} {blk : Hole} {r r' : Reg → Word} {M m1 : MachineState} {g : LHeap}
    {l' : HoleList} {used' : Nat} {v : Word} (hLp : Lp X V bS bL bF r M)
    (hH : Heap X (blk :: (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS)) (vkSL s X.ls) M) (hs2 : 2 ≤ s) (hs12 : s ≤ 12)
    (hRL : RunL X V s ts) (hTr : Tr X ts M)
    (hK : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (hmu : EVecW M (r .x20) (r .x9) (r .x25) V.cl.mu bm)
    (hEp : EVecAtH M (X.at_ 0x180) (V.cl.point.map Model.limbs) bp)
    (hEw : EVecAtH M (X.at_ 0x198) (V.cl.weights.map Model.limbs) bw)
    (hEv : EAtH M (X.at_ 0x1b0) (Model.limbs V.cl.value)) (h18 : r .x18 = BitVec.ofNat 64 (s - 1))
    (h19 : r .x19 = X.at_ 0x140) (h21 : r .x21 = X.at_ 0x5d8)
    (hat : AllocAt X.env.alloc M g (blk :: (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS) ++ X.live))
    (hhi : g.list.hi ≤ X.τ + vkSL s X.ls) (hd : g.list.deallocate blk.addr blk.size = some l')
    (hf : FrameW (StepW X.env (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS ++ X.live) X.sp) M m1)
    (hS : X.env.Static m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS ++ X.live))
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19)
    (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21) (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23)
    (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25) (e27 : r' .x27 = r .x27) :
    Hd X V s ts bO r' (m1.setMem allocA v) ∧
      FrameW (StepW X.env (bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS ++ X.live) X.sp) M (m1.setMem allocA v) := by
  obtain ⟨hEnt, -, hsv, hFW, -, hcode⟩ := hLp.1
  obtain ⟨-, hnd, hbs, hlv⟩ := hH
  set O := bm ++ bp ++ bw ++ bO ++ bF ++ bL ++ bS with hO
  have hsA : StepW X.env (O ++ X.live) X.sp allocA :=
    StepW.static (by rw [DG.hae]; decide) (by rw [DG.hae]; decide)
  have hf2 : FrameW (StepW X.env (O ++ X.live) X.sp) M (m1.setMem allocA v) := hf.setMem hsA
  have hlv2 : ∀ c ∈ X.live, c ∈ O ++ X.live := fun c hc => List.mem_append_right _ hc
  have hgl := hat.1
  have hcode2 : (m1.setMem allocA v).code = X.m.code := by rw [MachineState.code_setMem, hc, hcode]
  have hsl := DG.stk
  have hroom := DG.room
  have hg := hA.get.1
  have hFr' : Fr X r' (m1.setMem allocA v) := by
    refine ⟨hEnt, e2, fun k hk => ?_, FrameW.trans hFW hf2 fun a h => StepW.heapW h (fun c hc _ => hlv2 c hc)
      (by rw [hEnt.1, sp_toNat DG.top]; omega), X.env.static_setMem hS ?_, hcode2⟩
    · have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [DG.slot hf2 (by omega)]; exact hsv k hk
    · have := X.env.layout
      have hok := X.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [DG.hae] at hok this; simp only [AllocEnv.image] at hok this
      show 0xa0002008 < _ ∨ _ ≤ 0xa0002008; omega
  have sl : ∀ o, o < 0xa50 → (m1.setMem allocA v).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho => DG.slot hf2 ho
  have nB : ∀ c ∈ O, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → (m1.setMem allocA v).getMem x = M.getMem x :=
    fun c hc x h1 h2 => hf2 x (DG.notW_blk hg (List.mem_append_left _ hc) x h1 (by simpa only [Hole.stop] using h2))
  refine ⟨⟨bS, bL, bF, bm, bp, bw, Lp.keep G hLp hFr' (fun o ho => sl o (by omega))
      (fun c hc x h1 h2 => nB c (by simp only [hO, List.mem_append] at hc ⊢; rcases hc with h | h <;> simp [h])
        x h1 h2) e22 e23 e24 e27,
    ⟨⟨_, hA.get, le_trans (free_hi hgl (List.mem_cons_self ..) hd) hhi⟩, hnd.of_cons,
      fun c hc => hbs c (List.mem_cons_of_mem _ hc), fun c hc a ha => ?_⟩, hs2, hs12, hRL,
    tr_keep_step G DG hlv2 hTr hf2, hK,
    by rw [e20, e9, e25]; exact evecW_move hmu fun c hc x h1 h2 => nB c (by simp [hO, hc]) x h1 h2,
    DG.evec hg (fun c hc => by simp [hO, hc]) hf2 (by norm_num) hEp,
    DG.evec hg (fun c hc => by simp [hO, hc]) hf2 (by norm_num) hEw, ?_, e18.trans h18, e19.trans h19,
    e21.trans h21⟩, hf2⟩
  · simp only [Hole.Mem, Hole.stop] at ha
    exact (hf2 _ (DG.notW_blk hg (hlv2 c hc) a (by omega) (by omega))).trans (hlv c hc a (by
      simp only [Hole.Mem, Hole.stop]; omega))
  · obtain ⟨v0, v1⟩ := hEv
    refine ⟨?_, ?_⟩
    · rw [Drops.at_add] at v0 ⊢; exact (sl _ (by norm_num)).trans v0
    · rw [Drops.at_add] at v1 ⊢; exact (sl _ (by norm_num)).trans v1

/-! ## Labels 572 to 592: the niche test, the new claim staged -/

/-- **The memory after labels 585 to 592**: the new claim's point, weights and value copied from `0x5d8 .. 0x610`
to `0x180 .. 0x1b8`. -/
abbrev st572 (X : Ctx) (M : MachineState) : MachineState :=
  (((((((M.setMem (X.sp + 384#64) (M.getMem (X.sp + 1496#64))).setMem (X.sp + 392#64)
    (M.getMem (X.sp + 1504#64))).setMem (X.sp + 400#64) (M.getMem (X.sp + 1512#64))).setMem (X.sp + 408#64)
    (M.getMem (X.sp + 1520#64))).setMem (X.sp + 416#64) (M.getMem (X.sp + 1528#64))).setMem (X.sp + 424#64)
    (M.getMem (X.sp + 1536#64))).setMem (X.sp + 432#64) (M.getMem (X.sp + 1544#64))).setMem (X.sp + 440#64)
    (M.getMem (X.sp + 1552#64))

theorem fw572 {X : Ctx} (G : Geo X) (M : MachineState) : FrameW (FW X 0x180 0x1c0) M (st572 X M) := by
  intro a ha
  unfold FW at ha
  have n : ∀ o, 0x180 ≤ o → o < 0x1c0 → a ≠ X.sp + BitVec.ofNat 64 o := fun o h1 h2 =>
    ne_toNat (by rw [G.fr (by omega)]; omega)
  simp only [st572]
  rw [MachineState.getMem_setMem_ne (n 440 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 432 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 424 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 416 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 408 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 400 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 392 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 384 (by norm_num) (by norm_num))]

theorem st572_rd {X : Ctx} (G : Geo X) (M : MachineState) (j : Nat) (hj : j < 8) :
    (st572 X M).getMem (X.at_ (0x180 + 8 * j)) = M.getMem (X.at_ (0x5d8 + 8 * j)) := by
  simp only [st572, Ctx.at_]
  interval_cases j <;> simp (disch := exact spne G (by norm_num) (by norm_num) (by decide)) only
    [Nat.reduceMul, Nat.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

/-- **Labels 593 on, the old claim to free**: `Hd` with the old claim's three blocks, its `mu` in `x8`, `x26`, its
point and weights at `0x140`, `0x158`. -/
def D593 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bm bp bw, Hd X V s ts (bm ++ bp ++ bw) r M ∧ EB (r .x8) (r .x26) bm ∧
    (∃ es, EVecAtH M (X.at_ 0x140) es bp) ∧ (∃ es, EVecAtH M (X.at_ 0x158) es bw)

/-- **Label 593 from the staging**: the new claim's `mu` in `x20`, `x9`, `x25`, the rest at `0x180`. -/
theorem post572 {X : Ctx} (G : Geo X) {V : Vals} {s : Nat} {ts t' : Model.TState} {c' : KeccakClaim}
    {r r' : Reg → Word} {M : MachineState} {bS bL bF bC bN : List Hole}
    (hLp : Lp X V bS bL bF r M) (hs1 : 1 ≤ s) (hs12 : s < 12) (hRL : RunL X V s ts)
    (hK : Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts)
    (hcC : KeccakClaimAtH M (X.at_ 0x128) V.cl bC) (h18 : r .x18 = BitVec.ofNat 64 s)
    (h8 : r .x8 = M.getMem (X.at_ 0x130)) (h26 : r .x26 = M.getMem (X.at_ 0x128)) (h19 : r .x19 = X.at_ 0x140)
    (hrun : (Model.verifyLayerRust X.shape s V.cl).run ts = some (c', t'))
    (hH : Heap X (bN ++ bC ++ bF ++ bL ++ bS) (vkSL (s + 1) X.ls) M) (hT : Tr X t' M)
    (hcN : KeccakClaimAtH M (X.at_ 0x5c0) c' bN)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = M.getMem (X.at_ 0x5c8)) (e18 : r' .x18 = r .x18)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = M.getMem (X.at_ 0x5c0)) (e21 : r' .x21 = X.at_ 0x5d8)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = M.getMem (X.at_ 0x5d0)) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) :
    D593 X { V with cl := c' } (s + 1) t' r' (st572 X M) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hdd : s < X.shape.depth := by rw [shape_eq (Ctx.depth12 hLp.1.1)]; exact hs12
  have f1 := fw572 G M
  have hc1 : (st572 X M).code = M.code := by simp only [st572, MachineState.code_setMem]
  have hFr' := fw_fr G (by norm_num) hLp.1 f1 hc1 e2
  have rd := st572_rd G M
  generalize st572 X M = M' at f1 hc1 hFr' rd ⊢
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := id hH
  have hbh : ∀ c ∈ bN ++ bC ++ bF ++ bL ++ bS ++ X.live,
      X.env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ X.env.alloc.top := fun c hc =>
    ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩
  have sk : ∀ o, o < 0xa50 → o + 8 ≤ 0x180 ∨ 0x1c0 ≤ o → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h => f1 _ (fw_slot G ho h)
  have nB : ∀ c ∈ bN ++ bC ++ bF ++ bL ++ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat →
      x.toNat < c.stop → M'.getMem x = M.getMem x :=
    fun c hc x h1 h2 => f1 x (fw_blk G (hbh c hc) x h1 (by simpa only [Hole.stop] using h2))
  have hcC' := claim_move (a' := X.at_ 0x128) hcC (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have hmv : ∀ (o o' : Nat), o' = o + 0x458 → o + 24 ≤ 0x1c0 → 0x180 ≤ o → o % 8 = 0 →
      ∀ q ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (X.at_ o + BitVec.ofNat 64 q) = M.getMem (X.at_ o' + BitVec.ofNat 64 q) := by
    intro o o' e h1 h2 h3 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at hq
    subst e
    rcases hq with rfl | rfl | rfl <;> rw [Drops.at_add, Drops.at_add]
    · have := rd ((o - 0x180) / 8) (by omega)
      rwa [show 0x180 + 8 * ((o - 0x180) / 8) = o + 0 by omega,
        show 0x5d8 + 8 * ((o - 0x180) / 8) = o + 0x458 + 0 by omega] at this
    · have := rd ((o - 0x180) / 8 + 1) (by omega)
      rwa [show 0x180 + 8 * ((o - 0x180) / 8 + 1) = o + 8 by omega,
        show 0x5d8 + 8 * ((o - 0x180) / 8 + 1) = o + 0x458 + 8 by omega] at this
    · have := rd ((o - 0x180) / 8 + 2) (by omega)
      rwa [show 0x180 + 8 * ((o - 0x180) / 8 + 2) = o + 16 by omega,
        show 0x5d8 + 8 * ((o - 0x180) / 8 + 2) = o + 0x458 + 16 by omega] at this
  obtain ⟨bmo, bpo, bwo, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := id (claim_parts (by exact hcC'))
  obtain ⟨bm, bp, bw, hv, hmu, hpt, hwt, rfl⟩ := hcN
  have hw := evecW_of hmu
  rw [Drops.at_add, Drops.at_add, Drops.at_add, Drops.at_add] at hw
  rw [Drops.at_add] at hpt hwt
  refine ⟨bmo, bpo, bwo, ⟨bS, bL, bF, bm, bp, bw, (Lp.keep G hLp hFr' (fun o ho => sk o (by omega) (by omega))
      (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; rcases hc with h | h <;> simp [h])) e22 e23 e24
      e27).cl (sized_verifyLayer hLp.2.2.2.2.2.2.2.2.2.2.2.2.1 hrun), fw_heap G (by norm_num) hH f1,
    by omega, by omega, RunL.succ hs1 hRL hrun, fw_tr G (by norm_num) hT f1, Cont.step (V := V) hdd hK hrun,
    by rw [e20, e9, e25]; exact evecW_move hw fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2,
    EVecAtH.move hpt (hmv 0x180 (1472 + 24) rfl (by norm_num) (by norm_num) (by norm_num))
      fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2,
    EVecAtH.move hwt (hmv 0x198 (1472 + 48) rfl (by norm_num) (by norm_num) (by norm_num))
      fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2, ?_, by rw [e18, h18, Nat.add_sub_cancel], e19.trans h19,
    e21⟩, ?_, ⟨esP, hP⟩, ⟨esW, hW⟩⟩
  · obtain ⟨v0, v1⟩ := hv
    rw [Drops.at_add] at v0 v1
    refine ⟨?_, ?_⟩ <;> rw [Drops.at_add]
    · rw [Drops.at_add] at v0; exact (rd 6 (by norm_num)).trans v0
    · rw [Drops.at_add] at v1; exact (rd 7 (by norm_num)).trans v1
  · have hEB := evec_eb hM
    rw [e8, h8, e26, h26, ← sk 0x130 (by norm_num) (by omega), ← sk 0x128 (by norm_num) (by omega)]
    exact hEB

set_option maxHeartbeats 367000 in -- one executor run over both arms of the niche test
/-- **Labels 572 to 592**: the niche test; the layer's `Err` to label 670, its `Ok` staged (to 593). -/
theorem b572 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hP : P572 X V s ts r M)
    (k1 : ∀ V' ts' r' M', D593 X V' (s + 1) ts' r' M' → AtO p i Q ret X.top rest 1186 r' M')
    (k2 : ∀ r' M', E670 X r' M' → AtO p i Q ret X.top rest 1340 r' M') :
    AtO p i Q ret X.top rest 1144 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, hLp, hs1, hs12, hRL, hK, hcC, h18, h8, h26, h19, h21, hm⟩ := hP
  obtain ⟨hFr, -, hSres, -, hSegB, -, -, -, hEVL, hcF, s70, s100, -, -, h23, -, -⟩ := id hLp
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.2.1
  have h21' : r .x21 = X.sp + 1496#64 := h21
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hal := F.al
  have hdd : s < X.shape.depth := by rw [shape_eq (Ctx.depth12 hFr.1)]; exact hs12
  have hR := And.intro h2 (And.intro h21' h23)
  rcases hrun : (Model.verifyLayerRust X.shape s V.cl).run ts with _ | ⟨c', t'⟩ <;> rw [hrun] at hm
  · obtain ⟨hH, h0, hnf⟩ := hm
    have hc : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := errTag_eq ▸ h0
    have hMN := mnone_step hdd hK hrun hnf
    replace G : True → Geo X := fun _ => G
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1186, 1340] with [hL, hc]
    · exact k2 _ _ ⟨bS, bL, bF, bC, ⟨⟨hFr.1, Tactic.rf_get_x2 .., hFr.2.2⟩, hMN, hSres.1, Tactic.rf_get_x23 ..⟩,
        hH, ⟨⟨_, hcC⟩, ⟨⟨_, hcF⟩, s70, s100⟩, ⟨_, hEVL⟩, hSegB⟩, (Tactic.rf_get_x26 ..).trans h26,
        (Tactic.rf_get_x8 ..).trans h8⟩
    · exact absurd hc_1 hc
  · obtain ⟨bN, hH, hT, h0, hcN⟩ := hm
    have hnz : ¬ M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := errTag_eq ▸ h0
    replace G : True → Geo X := fun _ => G
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1186, 1340] with [hL, hnz]
    all_goals try exact absurd hc hnz
    exact k1 _ _ _ _ (post572 (G trivial) hLp hs1 hs12 hRL hK hcC h18 h8 h26 h19 hrun hH hT hcN
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-! ## Labels 593 to 626: the old claim's buffers freed -/

/-- **Label 603, the old claim's point and weights to free.** -/
def D603 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bp bw, Hd X V s ts (bp ++ bw) r M ∧ (∃ es, EVecAtH M (X.at_ 0x140) es bp) ∧
    (∃ es, EVecAtH M (X.at_ 0x158) es bw)

/-- **Label 615, the old claim's weights to free**, `x8` the hole list. -/
def D615 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bw, Hd X V s ts bw r M ∧ (∃ es, EVecAtH M (X.at_ 0x158) es bw) ∧ r .x8 = holesA

theorem perm_front (A : List Hole) (b : Hole) (C D : List Hole) :
    (A ++ (b :: C) ++ D).Perm (b :: (A ++ C ++ D)) :=
  List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega

set_option hygiene false in
/-- What a free's run reads off the frame (from `DG : Drops.Geo X`, `F`, `hLp : Lp X V bS bL bF r M`). -/
macro "free_setup" : tactic => `(tactic| (
  have hroom := DG.room; have hsp := sp_toNat DG.top; have hal := DG.al; have hwin := DG.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hLp.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := DG.hae
  have h2 : r .x2 = X.sp := hLp.1.2.1
  have h23 : r .x23 = allocA := hLp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

theorem k593 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (h : D593 X V s ts r M)
    (k : ∀ r' M', D603 X V s ts r' M' → AtO p i Q ret X.top rest 1206 r' M') :
    AtO p i Q ret X.top rest 1186 r M := by
  obtain ⟨bmo, bpo, bwo, hHd, hEB, hP, hW⟩ := h
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, hs2, hs12, hRL, hTr, hK, hmu, hEp, hEw, hEv, h18, h19, h21⟩ := id hHd
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hLp.1.1
  subst he
  free_setup
  by_cases h0 : r .x26 = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hHd
    have hR := And.intro h2 (And.intro h23 h0)
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1206] with [hL]
    all_goals try exact absurd rfl hc
    rw [List.nil_append] at hHd
    exact k _ _ ⟨bpo, bwo, Hd.regs G hHd (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..), hP, hW⟩
  · obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
    have hH' : Heap X (blk :: (bm ++ bp ++ bw ++ (bpo ++ bwo) ++ bF ++ bL ++ bS)) (vkSL s X.ls) M :=
      hH.perm (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        perm_front (bm ++ bp ++ bw) blk (bpo ++ bwo) (bF ++ bL ++ bS))
    obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH'
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
    have hgD := F.hD.site hae (b := blk)
      (lv := blk :: (bm ++ bp ++ bw ++ (bpo ++ bwo) ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
      (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
    have hA' : AllocAtS X.env M g (blk :: (bm ++ bp ++ bw ++ (bpo ++ bwo) ++ bF ++ bL ++ bS ++ X.live)) :=
      AllocAtS.intro hat
    have hR := And.intro h2 h23
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1206] with [hL] using [hgD]
    all_goals try exact absurd hc h0
    · exact hLp.1.2.2.2.2.1
    · rw [hae]; rfl
    any_goals (first | decide | exact (hwin.after (hret1_19.trans hLp.1.2.2.2.2.2)).noCodeAt (by decide) (by decide))
    have hf2 : FrameW (StepW X.env (bm ++ bp ++ bw ++ (bpo ++ bwo) ++ bF ++ bL ++ bS ++ X.live) X.sp) M
        (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)) :=
      FrameW.setMem hret1_14 (StepW.static (by rw [hae]; decide) (by rw [hae]; decide))
    have hg := hret1_18.get.1
    obtain ⟨esP, hP⟩ := hP
    obtain ⟨esW, hW⟩ := hW
    exact k _ _ ⟨bpo, bwo, (hd_free G DG hLp hH' hs2 hs12 hRL hTr hK hmu hEp hEw hEv h18 h19 h21 hat hhi hd' hret1_14
      hret1_15 hret1_19 hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)).1,
      ⟨esP, DG.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hP⟩,
      ⟨esW, DG.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hW⟩⟩

set_option maxHeartbeats 468000 in -- one executor run: the conditional free and its allocator site
theorem k603 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (h : D603 X V s ts r M)
    (k : ∀ r' M', D615 X V s ts r' M' → AtO p i Q ret X.top rest 1230 r' M') :
    AtO p i Q ret X.top rest 1206 r M := by
  obtain ⟨bpo, bwo, hHd, ⟨esP, hP⟩, hW⟩ := h
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, hs2, hs12, hRL, hTr, hK, hmu, hEp, hEw, hEv, h18, h19, h21⟩ := id hHd
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hLp.1.1
  subst he
  free_setup
  have hEB := evec_eb hP
  by_cases h0 : M.getMem (X.at_ 0x140) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hHd
    have hR := And.intro h2 h23
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1230] with [hL]
    all_goals try exact absurd h0 hc
    rw [List.nil_append] at hHd
    exact k _ _ ⟨bwo, Hd.regs G hHd (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..), hW,
      (Tactic.rf_get_x8 ..).trans (by decide : allocA + 8#64 = holesA)⟩
  · obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
    have hH' : Heap X (blk :: (bm ++ bp ++ bw ++ bwo ++ bF ++ bL ++ bS)) (vkSL s X.ls) M :=
      hH.perm (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        perm_front (bm ++ bp ++ bw) blk bwo (bF ++ bL ++ bS))
    obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH'
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
    have hgD := F.hD.site hae (b := blk)
      (lv := blk :: (bm ++ bp ++ bw ++ bwo ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
      (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
    have hA' : AllocAtS X.env M g (blk :: (bm ++ bp ++ bw ++ bwo ++ bF ++ bL ++ bS ++ X.live)) :=
      AllocAtS.intro hat
    have hR := And.intro h2 h23
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1230] with [hL] using [hgD]
    · exact absurd hc h0
    · exact hLp.1.2.2.2.2.1
    · rw [hae]; rfl
    · exact hba.symm
    · exact hbsz.symm
    any_goals (first | decide | exact (hwin.after (hret1_19.trans hLp.1.2.2.2.2.2)).noCodeAt (by decide) (by decide))
    have hf2 : FrameW (StepW X.env (bm ++ bp ++ bw ++ bwo ++ bF ++ bL ++ bS ++ X.live) X.sp) M
        (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)) :=
      FrameW.setMem hret1_14 (StepW.static (by rw [hae]; decide) (by rw [hae]; decide))
    have hg := hret1_18.get.1
    obtain ⟨esW, hW⟩ := hW
    exact k _ _ ⟨bwo, (hd_free G DG hLp hH' hs2 hs12 hRL hTr hK hmu hEp hEw hEv h18 h19 h21 hat hhi hd' hret1_14
      hret1_15 hret1_19 hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)).1,
      ⟨esW, DG.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hW⟩,
      (Tactic.rf_get_x8 ..).trans (by decide : allocA + 8#64 = holesA)⟩

set_option maxHeartbeats 465000 in -- one executor run: the conditional free and its allocator site
theorem k615 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {s : Nat}
    {ts : Model.TState} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (h : D615 X V s ts r M)
    (k : ∀ r' M', C541 X V s ts r' M' → AtO p i Q ret X.top rest 1082 r' M') :
    AtO p i Q ret X.top rest 1230 r M := by
  obtain ⟨bwo, hHd, ⟨esW, hW⟩, h8⟩ := h
  obtain ⟨bS, bL, bF, bm, bp, bw, hLp, hH, hs2, hs12, hRL, hTr, hK, hmu, hEp, hEw, hEv, h18, h19, h21⟩ := id hHd
  have G := Geo.of he F hE
  have DG := Drops.Geo.of he F hLp.1.1
  subst he
  free_setup
  have hEB := evec_eb hW
  by_cases h0 : M.getMem (X.at_ 0x158) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hHd
    have hR := And.intro h2 (And.intro h23 h8)
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1082] with [hL]
    all_goals try exact absurd h0 hc
    exact k _ _ (c541_of (Hd.regs G hHd (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)))
  · obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
    have hH' : Heap X (blk :: (bm ++ bp ++ bw ++ [] ++ bF ++ bL ++ bS)) (vkSL s X.ls) M :=
      hH.perm (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        perm_front (bm ++ bp ++ bw) blk [] (bF ++ bL ++ bS))
    obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH'
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
    have hgD := F.hD.site hae (b := blk)
      (lv := blk :: (bm ++ bp ++ bw ++ [] ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
      (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
    have hA' : AllocAtS X.env M g (blk :: (bm ++ bp ++ bw ++ [] ++ bF ++ bL ++ bS ++ X.live)) :=
      AllocAtS.intro hat
    have hR := And.intro h2 (And.intro h23 h8)
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1082] with [hL] using [hgD]
    · exact absurd hc h0
    · exact hLp.1.2.2.2.2.1
    · rw [hae]; rfl
    · exact hba.symm
    · exact hbsz.symm
    any_goals (first | decide | exact (hwin.after (hret1_19.trans hLp.1.2.2.2.2.2)).noCodeAt (by decide) (by decide))
    exact k _ _ (c541_of (hd_free G DG hLp hH' hs2 hs12 hRL hTr hK hmu hEp hEw hEv h18 h19 h21 hat hhi hd'
      hret1_14 hret1_15 hret1_19 hret1_18 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)).1)

theorem layer_proof : LayerGoal env p i L n need :=
  fun _ _ _ _ _ _ _ _ _ he F hE hst hC k1 k2 =>
    b564 he F hE hst hC fun _ _ hP => b572 he F hE hP (fun V' ts' _ _ h2 =>
      k593 he F hE h2 fun _ _ h3 => k603 he F hE h3 fun _ _ h4 => k615 he F hE h4 fun r5 M5 h5 => k1 V' ts' r5 M5 h5) k2

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.layer_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.layer_proof

end Rv64mc.ProofF.Keccak.VerifyKeccak
