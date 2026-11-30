/-
  Rv64mc.Proof.WalkC.S5TFE

  Part D of the tail of `walk`'s combined part `S5C`, its second clone (template labels 473 to 493), `WalkB.d2aB`
  re-run with the functional fact: the public point cloned again from its source (`SrcF` at `s6`; the clone at
  `sp + 0x458` holds it, fresh, above the claims' buffer), `multilinear_eval::<K>` of the halves' high words at the
  challenge (`Ok`, the line `pubV`, so its `Err` is refuted), to `J494C`.

  ## Main results

  * `d2aC`
-/

import Rv64mc.Proof.WalkC.S5TFD2

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS J473 J494 X192)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec W5F)
open Rv64mc.Proof.WalkB (CtxB SB5 XT5 nB5 cL5 cC5 cA5 cT5 cGr5 cMl5 J473B J494B CkPB CkQB MePB MeQB fitT)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **Part D, labels 473 to 493, functionally and with no abort**: from `J473C`, the point cloned again, the second
    `multilinear_eval::<K>` (never `Err`), to `J494C`. -/
theorem d2aC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needE : Nat} (hnK : 1264 + needK ≤ need) (hnE : 1264 + needE ≤ need)
    (hcl : HoldsT env p L.clone.idx needK (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hclF : Runtime.CloneEF.CloneSpecF env p L.clone.idx needK)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hmeF : Multilinear.MultilinearEvalKW.FnT env p L.multilinearEvalK.idx needE)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (gB : Goes env p i Q ret top rest regs m 988 (J494C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 946 (J473C Ms c0 q0 rq rn La bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, hb, c, q, l, hT, h20, h18⟩, hPL, hlb, hXT⟩, hF⟩
  obtain ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hn1, hKF, hcc, hx24, hx25, hx26, hx21, hx27,
    hSrc⟩ := hF
  rw [hT.wc, hT.wq, hT.wl] at hcc
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  rw [hT.wq, hT.wl] at hXT
  rw [hT.w70] at hlb
  have hck' := ckKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5) hcl hclF hC hH hlim htop hal ((pubPt ch nn).map Model.limbs)
  have hme' := meKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5 + cC5) hme hmeF hC hH hlim htop hal
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT hb)
  have hY := PLift.up (And.intro hPL (And.intro hlb (And.intro hXT hfit)))
  have hZ := PLift.up (And.intro hcc (And.intro hKF (And.intro hn1 (And.intro hx24 (And.intro hx25 (And.intro hx26
    (And.intro hx21 (And.intro hx27 hSrc))))))))
  clear hT hb hPL hlb hXT hfit hSB hcc hKF hn1 hx24 hx25 hx26 hx21 hx27 hSrc
  rv_introT hR'
  rv_symT hp stop [988, 384] with [hL, hlim] using [hck', hme']
  all_goals obtain ⟨hPL, hlb, hXT, hfit⟩ := hY.down
  · obtain ⟨hT, hb⟩ := hX.down
    obtain ⟨-, -, -, -, -, -, -, hx27, ⟨hSE, hSL, -⟩⟩ := hZ.down
    have hlen : ((pubPt ch nn).map Model.limbs).length = nn := by rw [List.length_map, pubPt_len]
    unfold CkPC
    refine ⟨by
      unfold CkPB WalkT.CkP
      exact ⟨⟨rfl, rfl, hb, hT⟩, hXT, hPL.2.1, hfit _ (cA5 + cGr5) _ (by have := hXT.nx; omega)
        (by unfold cT5; omega)⟩, ?_⟩
    unfold Runtime.CloneEF.Src
    refine ⟨?_, ?_, .inr (.inl ?_)⟩
    · change EListAt _ (R .x22) _
      exact hSE
    · change (R .x27).toNat = _
      rw [hx27, hlen]
    · change (R .x22).toNat + 16 * _ ≤ (top + 18446744073709551464#64).toNat
      rw [hlen]
      unfold Env.Live at hSL
      have : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      omega
  · unfold CkQC at hret1_16
    obtain ⟨hret1_16, -⟩ := hret1_16
    unfold CkQB WalkT.CkQ at hret1_16
    unfold MePB WalkT.MeP
    exact ⟨⟨rfl, rfl, hret1_16.1.1, hret1_16.1.2.1, hret1_16.1.2.2⟩, hret1_16.2.1,
      hfit _ (cA5 + cGr5 + cC5) _ (by have := hret1_16.2.1.nx; omega) (by unfold cT5; omega)⟩
  all_goals unfold MeQC at hret2_16
  all_goals obtain ⟨hret2_16, hRes⟩ := hret2_16
  all_goals unfold MeQB WalkT.MeQ at hret2_16
  all_goals obtain ⟨-, -, -, hx24, hx25, hx26, hx21, hx27, -⟩ := hZ.down
  all_goals change Rv64mc.Spec.Whir.ResultEAt m2 (top + 18446744073709551056#64) (Model.multilinearEvalRust
    [Model.eNew (R .x26), Model.eNew (R .x21)] [Model.ofLimbsW (R .x24, R .x25)]) at hRes
  all_goals rw [hx26, hx21, hx24, hx25, show ((Model.limbs ch).1, (Model.limbs ch).2) = Model.limbs ch from rfl,
    Model.ofLimbsW_limbs, pubV_eq] at hRes
  all_goals obtain ⟨t0, ev⟩ := hRes
  all_goals simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, EAt, Layouts.E.c0,
    Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at t0 ev
  · unfold CkQC at hret1_16
    obtain ⟨hret1_16, hEL1, hcap1, hFr1⟩ := hret1_16
    unfold CkQB at hret1_16
    refine gB _ _ ⟨⟨⟨rfl, h8, hret2_16.1.2.2, hret2_16.1.2.1, c, q, l, hret2_16.1.1, h20, h18⟩, hPL,
      hret2_16.2.2.trans hret1_16.2.2, by rw [hret2_16.1.1.w70]; exact hlb, ?_⟩, ?_⟩
    · rw [hret2_16.1.1.wq, hret2_16.1.1.wl]
      exact hret2_16.2.1
    obtain ⟨hT, -⟩ := hX.down
    obtain ⟨hcc, hKF, hn1, -⟩ := hZ.down
    have hnl := (env.next M).isLt
    have hlen : ((pubPt ch nn).map Model.limbs).length = nn := by rw [List.length_map, pubPt_len]
    have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
    have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
    have o2 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551464#64 → SretVecOut r X a →
        top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun r X a e ha => by
      unfold SretVecOut InRange at ha; rw [e, e152] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
    have o3 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551056#64 →
        Rv64mc.Spec.Whir.SretOut 24 r X a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun r X a e ha => by
        unfold Rv64mc.Spec.Whir.SretOut InRange at ha; rw [e, es] at ha; omega
    have hK1 : Keep5N env top M m1 (q.toNat + 48 * (l + 1#64).toNat) (q.toNat + 48 * c.toNat) := by
      refine keep5N_frame hret1_14 hnx0 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => ?_
      have := o2 _ _ a rfl ha
      omega
    have hK2 : Keep5N env top m1 m2 (q.toNat + 48 * (l + 1#64).toNat) (q.toNat + 48 * c.toNat) := by
      refine keep5N_frame hret2_14 hret1_14.2.1 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => ?_
      have := o3 _ _ a rfl ha
      omega
    have hw : ∀ b : Word, (W5F top b ∨ TW top b) → top.toNat - 1200 ≤ b.toNat ∧
        (b.toNat < top.toNat - 752 ∨ top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336) := fun b hb => by
      unfold W5F TW at hb; omega
    have hKF2 : KF top Ms M1 m2 := by
      refine (hKF.frame fun b hb => callK hret1_14 hlim (by have := hw b hb; omega) fun ho => by
        have := o2 _ _ b rfl ho; have := hw b hb; omega).frame fun b hb =>
          callK hret2_14 hlim (by have := hw b hb; omega) fun ho => by
            have := o3 _ _ b rfl ho; have := hw b hb; omega
    change (R .x27).toNat = 0 ∨ env.Fresh M m1 (vecPtr m1 (top + 18446744073709551464#64)) ((R .x27).toNat * 16)
      at hFr1
    rw [hx27] at hFr1
    have hn30 : nn ≤ 30 := by have := hPL.2.1; rw [hx27] at this; exact this
    have hn0 : 1 ≤ nn := by have := hPL.1; rw [hx27] at this; exact this
    obtain ⟨hF1a, hF1b⟩ := hFr1.resolve_left (by omega)
    have k3 : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
        m2.getMem b = m1.getMem b := fun b h1 h2' =>
      callK hret2_14 hlim h1 fun ho => by have := o3 _ _ b rfl ho; omega
    have ep : vecPtr m2 (top + 18446744073709551464#64) = vecPtr m1 (top + 18446744073709551464#64) := by
      unfold vecPtr
      exact k3 _ (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega), e152]; omega)
        (.inr (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega), e152]; omega))
    have hcl := hT.st.cl.1
    refine ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hn1.trans (hret1_14.1.trans hret2_14.1), hKF2,
      ?_, hx27, ev.1, ev.2, ?_, ?_, ?_, ?_⟩
    · rw [hret2_16.1.1.wc, hret2_16.1.1.wq, hret2_16.1.1.wl]
      exact (hcc.keep hK1).keep hK2
    · change vecCap m1 (top + 18446744073709551464#64) = R .x27 at hcap1
      show vecCap m2 (top + 18446744073709551464#64) = R .x27
      unfold vecCap at hcap1 ⊢
      simp only [Layouts.Vec.cap, BitVec.add_zero] at hcap1 ⊢
      rw [k3 _ (by rw [e152]; omega) (.inr (by rw [e152]; omega))]
      exact hcap1
    · rw [ep]
      refine hEL1.keep fun b hb => hret2_14.getMem_below_next hret1_14.2.1 ?_ fun ho => ?_
      · unfold InRange at hb; rw [hlen] at hb; simp only [Layouts.E.byteSize] at hb ⊢; omega
      · have := o3 _ _ b rfl ho; unfold InRange at hb; rw [hlen] at hb; simp only [Layouts.E.byteSize] at hb
        have := hF1b; have := hret1_14.2.1; omega
    · rw [ep]; unfold Env.Live; have := hret2_14.1; omega
    · rw [ep, hret2_16.1.1.wc, hret2_16.1.1.wq]
      rcases hcl with h0 | ⟨-, h2', -⟩
      · exact .inl h0
      · right; unfold Env.Live at h2'; omega
  · exfalso
    exact hc t0

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.d2aC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.d2aC
