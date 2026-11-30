/-
  Rv64mc.Proof.WalkC.S5TFD2

  Part D of the tail of `walk`'s combined part `S5C`, its first push (template labels 440 to 472), `WalkB.d1B` re-run
  with the functional fact: the first `multilinear_eval::<K>`'s `Err` refuted (`J440C` has it `Ok`), the clone's
  header copied (`CP`), the claims grown when full (`gwKC`: the new buffer fresh, the claims' words moved,
  `CCsN.grow`), the first public claim (column `0`, the clone at `sp + 0x458` as its point, the low line as its
  value) pushed (`pushF`, `srcF_F7`), to `J473C`.

  ## Main results

  * `vp152`, `d1C`
-/

import Rv64mc.Proof.WalkC.S5TFG

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS J440 J473 X192 F7 G1 G2 GwP GwQ sh48 cwin)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec W5F)
open Rv64mc.Proof.WalkB (CtxB SB5 XT5 nB5 cL5 cC5 cA5 cT5 cGr5 J440B J473B GwPB GwQB fitT xt_F7)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

/-- The clone's header at `sp + 0x458` as words. -/
theorem vp152 (M : MachineState) (top : Word) :
    vecPtr M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551472#64) ∧
      vecCap M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) := by
  unfold vecPtr vecCap
  simp only [Layouts.Vec.ptr, Layouts.Vec.cap, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, and_self]

/-- A word below 30 as a `BitVec` literal. -/
theorem ofNat_of_toNat {x : Word} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word `grow_one` writes at the header `top - 296` lies at or above it. -/
theorem growOut_ge {r : Reg → Word} {X : MachineState} {a top : Word} (e : r .x10 = top + 18446744073709551320#64)
    (h : GrowOut r X a) (ht : 1264 ≤ top.toNat) : top.toNat - 296 ≤ a.toNat := by
  have htl := top.isLt
  rcases WalkT.growOut_at h e with h | h
  · rw [h, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [h, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

set_option hygiene false in
/-- The window and alignment side goals of a claim's stores, in either branch of the grow test. -/
local macro "wsideC" : tactic => `(tactic| first
  | (have hT := hX.down.1
     have hlc : l.toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
       hc (by rw [hT.w70, hT.wc]; exact BitVec.eq_of_toNat_eq e)
     rw [show R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
       M.getMem (top + 18446744073709550464#64) <<< 4) = q + BitVec.ofNat 64 (48 * l.toNat) by
       rw [h18, hT.w70, sh48]]
     first
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).1
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).2
       | exact (cwin hT.st hend hlc).2.1
       | exact (cwin hT.st hend hlc).2.2)
  | (unfold GwQC at hret1_16
     obtain ⟨hret1_16, -, -⟩ := hret1_16
     unfold GwQB GwQ at hret1_16
     obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, -⟩, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
       m1.getMem (top + 18446744073709550464#64) <<< 4) = q' + BitVec.ofNat 64 (48 * l.toNat) by
       rw [hT1.wq, hT1.w70, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

/- One executor run through the copies, the grow and the claim's seven stores, with both branches' closing (the
   push's no-abort cut and the functional fact), exceeds the default heartbeats when elaborated synchronously; the
   limit is about 1.5 times the use measured with `#count_heartbeats` under `Elab.async false` (200179). -/
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **Part D, labels 440 to 472, functionally and with no abort**: from `J440C`, the clone's header copied, the
    claims grown when full, the first public claim pushed, to `J473C`. -/
theorem d1C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (gJ : Goes env p i Q ret top rest regs m 946 (J473C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 880 (J440C Ms c0 q0 rq rn La bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, hb, hV, c, q, l, hT, h18⟩, hPL, h480, hlb, hXT⟩, hF⟩
  obtain ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hn1, hKF, hcc, hx24, hx25, hx20, hx21, hx27,
    hx10, hx23, hx19, hcap, hPt, hSrc⟩ := hF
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
  have hgo' := gwKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5) hgo hC hH hlim htop hal
  have hT1' := WalkT.T5.frame (a := top + 18446744073709551368#64) (v := M.getMem (top + 18446744073709551464#64))
    hT hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT2 := WalkT.T5.frame (a := top + 18446744073709551376#64) (v := M.getMem (top + 18446744073709551472#64))
    hT1' hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT3 := WalkT.T5.frame (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
    hT2 hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hX3 := ((hXT.frame hT.st hlim (by tn) (by tn)).frame hT1'.st hlim (by tn) (by tn)).frame hT2.st hlim
    (by tn) (by tn) (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
  have n3 : env.next
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
      (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
      (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) = env.next M := by
    unfold Env.next; rdm
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT (And.intro hb (And.intro hV (And.intro hT3 n3))))
  have hY := PLift.up (And.intro hPL (And.intro h480 (And.intro hlb (And.intro hX3 (And.intro hfit hSB.ok)))))
  have hZ := PLift.up (And.intro hcc (And.intro hKF (And.intro hn1 (And.intro hx24 (And.intro hx25 (And.intro hx20
    (And.intro hx21 (And.intro hx27 (And.intro hx23 (And.intro hx19 (And.intro hcap (And.intro hPt hSrc))))))))))))
  clear hT hb hV hT1' hT2 hT3 n3 hXT hX3 hPL h480 hlb hfit hSB hcc hKF hn1 hx24 hx25 hx20 hx21 hx27 hx23 hx19 hcap
    hPt hSrc
  rv_introT hR'
  rv_symT hp stop [946, 384] with [hL, hlim, hx10] using [hgo']
  · exfalso; exact hc hx10
  all_goals try wsideC
  all_goals obtain ⟨hPL, h480, hlb, hX3, hfit, hOk⟩ := hY.down
  · obtain ⟨hT, hb, hV, hT3, n3⟩ := hX.down
    have hlc : l.toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [hT.w70, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    obtain ⟨hTF, nF⟩ := WalkT.push1 (v24 := 0#64) (v32 := R .x23) (v40 := R .x19)
      (w := M.getMem (top + 18446744073709550464#64) + 1#64)
      (a := R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
        M.getMem (top + 18446744073709550464#64) <<< 4)) hT3 hC hH hlim hlc (by rw [h18, hT.w70, sh48]) hV
      (by rw [n3]) (by rdm; rw [MachineState.getMem_setMem_eq]) (by rdm; rw [MachineState.getMem_setMem_eq]) rfl
      (by rw [hT.w70])
    refine gJ _ _ ⟨⟨⟨rfl, h8, hb.mono (by rw [nF, n3]), c, q, l, hTF, by simp only [Tactic.rf]; rw [hT.w70], h18⟩,
      hPL, by rw [hTF.w70]; rw [hT.wl] at hlb; exact hlb, ?_⟩, ?_⟩
    · rw [hTF.wq, hTF.wl]
      refine (xt_F7 hX3 hT3.st hlim hlc (by rw [h18, hT.w70, sh48]) hOk.ok hPL (col := 0) (by decide) rfl ?_).mono
        (Nat.le_add_right _ _)
      rw [h480]
    obtain ⟨hcc, hKF, hn1, hx24, hx25, hx20, hx21, hx27, hx23, hx19, hcap, ⟨hPE, hPLv, hPap⟩, ⟨hSE, hSL, hSap⟩⟩ :=
      hZ.down
    rw [hT.wc, hT.wq] at hPap hSap
    have hnl := (env.next M).isLt
    have hq : q.toNat + 48 * c.toNat ≤ (env.next M).toNat := by
      rcases hT.st.cl.1 with h0 | ⟨-, h2', -⟩
      · omega
      · unfold Env.Live at h2'; omega
    have hlen := pubPt_len ch nn
    obtain ⟨r0, r8, r16⟩ := cp_rd (M := M) (top := top)
    obtain ⟨ep, ec⟩ := vp152 M top
    have hlow : ∀ b : Word, b.toNat < (env.next M).toNat → (CP M top).getMem b = M.getMem b :=
      fun b hb => cp_get (by omega) (.inl (by omega))
    have hnC : env.next (CP M top) = env.next M := n3
    have hwc : (CP M top).getMem (top + 18446744073709551320#64) = c := by
      rw [cp_get (by omega) (.inl (by tn))]; exact hT.wc
    have hwq : (CP M top).getMem (top + 18446744073709551328#64) = q := by
      rw [cp_get (by omega) (.inl (by tn))]; exact hT.wq
    have ha : R .x18 + (M.getMem (top + 18446744073709550464#64) <<< 5 +
        M.getMem (top + 18446744073709550464#64) <<< 4) = q + BitVec.ofNat 64 (48 * l.toNat) := by
      rw [h18, hT.w70, sh48]
    have hx27' : R .x27 = BitVec.ofNat 64 nn := ofNat_of_toNat hx27
    have hn30 : nn ≤ 30 := by have := hPL.2.1; rw [hx27] at this; exact this
    have hF := pushF (B := CP M top) (Ms := Ms) (M1 := M1) (a := R .x18 + (M.getMem (top + 18446744073709550464#64)
      <<< 5 + M.getMem (top + 18446744073709550464#64) <<< 4)) (v16 := M.getMem (top + 18446744073709551480#64))
      (v24 := 0#64) (v32 := R .x23) (v40 := R .x19) (w := M.getMem (top + 18446744073709550464#64) + 1#64)
      (P := vecPtr M (top + 18446744073709551464#64)) (capW := M.getMem (top + 18446744073709551464#64))
      (cl := ⟨0, pubPt ch nn, pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch⟩)
      (hcc.keep (cp_keep hlim hnx0)) (cp_kf hKF (by omega)) (by rw [hnC]; exact hn1) ha hlc (by rw [hnC]; exact hq)
      (by rw [hnC]; exact hnx0) hlim hwc hwq (by rw [hT.w70])
      (hPE.keep fun b hb => hlow b (by
        unfold InRange at hb; unfold Env.Live at hPLv; simp only [Layouts.E.byteSize, List.length_map] at hb
        rw [hlen] at hb; omega))
      (by unfold Env.Live at hPLv ⊢; rw [hnC]; simpa only [hlen] using hPLv) (.inl (by omega))
      (by rw [r0]) (by rw [r8, ep]) (by rw [← ec, hcap, hx27, hlen]) (by rw [← ec, hcap, hx27]; omega)
      (by rw [h480, hx27', hlen]) rfl (Nat.two_pow_pos 64) hx23 hx19
    rw [pubC_take1] at hF
    obtain ⟨hF1, hF2, hF3⟩ := hF
    refine ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hF3, hF2, hF1, by simp only [Tactic.rf]; exact hx24,
      by simp only [Tactic.rf]; exact hx25, by simp only [Tactic.rf]; exact hx20, by simp only [Tactic.rf]; exact hx21,
      by simp only [Tactic.rf]; exact hx27, ?_⟩
    simp only [Tactic.rf]
    exact srcF_F7 ha hlc (by rw [hnC]; exact hq) (by rw [hnC]; exact hnx0) hlim hwc hwq
      (hSE.keep fun b hb => hlow b (by
        unfold InRange at hb; unfold Env.Live at hSL; simp only [Layouts.E.byteSize, List.length_map] at hb
        rw [hlen] at hb; omega))
      (by unfold Env.Live at hSL ⊢; rw [hnC]; exact hSL) (by omega)
  · obtain ⟨hT, hb, -, hT3, n3⟩ := hX.down
    have e := congrArg BitVec.toNat hc
    rw [hT.w70, hT.wc] at e
    rw [hT.wl] at hlb
    unfold GwPB GwP
    exact ⟨⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩, hX3, by omega,
      hfit _ cA5 _ hX3.nx (by unfold cT5; omega)⟩
  · obtain ⟨hT, -, hV, -, n3⟩ := hX.down
    unfold GwQC at hret1_16
    obtain ⟨hret1_16, hfrG, hwG⟩ := hret1_16
    unfold GwQB GwQ at hret1_16
    obtain ⟨⟨⟨c', q', hT1, hlc1⟩, hb1, hk1⟩, hXg⟩ := hret1_16
    have hn1' := hret1_14.1
    rw [n3] at hn1'
    obtain ⟨hTF, nF⟩ := WalkT.push1 (v16 := m1.getMem (top + 18446744073709551384#64)) (v24 := 0#64)
      (v32 := R .x23) (v40 := R .x19) (w := m1.getMem (top + 18446744073709550464#64) + 1#64)
      (a := m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
        m1.getMem (top + 18446744073709550464#64) <<< 4)) hT1 hC hH hlim hlc1 (by rw [hT1.wq, hT1.w70, sh48]) hV
      hn1' (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq])
      (by rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]) (by rw [hT1.w70])
    rw [hT1.wq] at hXg
    refine gJ _ _ ⟨⟨⟨rfl, h8, hb1.mono (by rw [nF]), c', q', l, hTF, by simp only [Tactic.rf]; rw [hT1.w70],
      by simp only [Tactic.rf]; exact hT1.wq⟩, hPL, by rw [hTF.w70]; rw [hT.wl] at hlb; exact hlb, ?_⟩, ?_⟩
    · rw [hTF.wq, hTF.wl]
      refine (xt_F7 hXg hT1.st hlim hlc1 (by rw [hT1.wq, hT1.w70, sh48]) hOk.ok hPL (col := 0) (by decide) rfl
        ?_).mono (Nat.le_refl _)
      rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq, h480]
    obtain ⟨hcc, hKF, hn1, hx24, hx25, hx20, hx21, hx27, hx23, hx19, hcap, ⟨hPE, hPLv, hPap⟩, ⟨hSE, hSL, hSap⟩⟩ :=
      hZ.down
    rw [hT1.wc, hT1.wq] at hfrG
    have hnl := (env.next M).isLt
    have hlen := pubPt_len ch nn
    obtain ⟨r0, r8, r16⟩ := cp_rd (M := M) (top := top)
    obtain ⟨ep, ec⟩ := vp152 M top
    have hnC : env.next (CP M top) = env.next M := n3
    have hnxC : (env.next (CP M top)).toNat ≤ env.heapEnd.toNat := by rw [hnC]; exact hnx0
    have og : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551320#64 → GrowOut r X a →
        top.toNat - 296 ≤ a.toNat := fun r X a e ha => growOut_ge e ha (by omega)
    have hbel : ∀ b : Word, b.toNat < (env.next (CP M top)).toNat → m1.getMem b = (CP M top).getMem b :=
      fun b hb => hret1_14.getMem_below_next hnxC hb fun ho => by have := og _ _ b rfl ho; rw [hnC] at hb; omega
    have hlow : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      (hbel b (by rw [hnC]; exact hb)).trans (cp_get (by omega) (.inl (by omega)))
    have hkk : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → b.toNat ≠ top.toNat - 296 → b.toNat ≠ top.toNat - 288 →
        m1.getMem b = (CP M top).getMem b := fun b h1 h2 h3 => hk1 b h1 h2 h3
    have ha : m1.getMem (top + 18446744073709551328#64) + (m1.getMem (top + 18446744073709550464#64) <<< 5 +
        m1.getMem (top + 18446744073709550464#64) <<< 4) = q' + BitVec.ofNat 64 (48 * l.toNat) := by
      rw [hT1.wq, hT1.w70, sh48]
    have hx27' : R .x27 = BitVec.ofNat 64 nn := ofNat_of_toNat hx27
    have hn30 : nn ≤ 30 := by have := hPL.2.1; rw [hx27] at this; exact this
    have hPLv' := hPLv
    have hSL' := hSL
    unfold Env.Live at hPLv' hSL'
    have hccG : CCsN env top m1 c' q' l (bus.claims ++ Model.tableClaimsRust evs ++ (pubC pi ch nn).take 0) :=
      (hcc.keep (cp_keep hlim hnx0)).grow hlc1.le hfrG (fun j hj o ho ho8 => by
        rw [← hT1.wq]; exact hwG j hj o ho ho8) hbel
    have hF := pushF (B := m1) (Ms := Ms) (M1 := M1) (a := m1.getMem (top + 18446744073709551328#64) +
      (m1.getMem (top + 18446744073709550464#64) <<< 5 + m1.getMem (top + 18446744073709550464#64) <<< 4))
      (v16 := m1.getMem (top + 18446744073709551384#64))
      (v24 := 0#64) (v32 := R .x23) (v40 := R .x19) (w := m1.getMem (top + 18446744073709550464#64) + 1#64)
      (P := vecPtr M (top + 18446744073709551464#64)) (capW := M.getMem (top + 18446744073709551464#64))
      (cl := ⟨0, pubPt ch nn, pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch⟩)
      hccG ((cp_kf hKF (by omega)).frame fun b hb => hkk b (by unfold W5F TW at hb; omega)
        (by unfold W5F TW at hb; omega) (by unfold W5F TW at hb; omega))
      (hn1.trans hn1') ha hlc1 (by have := hfrG.2; omega) hret1_14.2.1 hlim hT1.wc hT1.wq (by rw [hT1.w70])
      (hPE.keep fun b hb => hlow b (by
        unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb
        rw [hlen] at hb; omega))
      (by unfold Env.Live; rw [hlen]; have := hret1_14.1; rw [hnC] at this; omega)
      (.inr (by have := hfrG.1; rw [hnC] at this; rw [hlen]; omega))
      (by rw [hkk _ (by tn) (by tn) (by tn), r0]) (by rw [hkk _ (by tn) (by tn) (by tn), r8, ep])
      (by rw [← ec, hcap, hx27, hlen]) (by rw [← ec, hcap, hx27]; omega)
      (by rw [hkk _ (by tn) (by tn) (by tn), r16, h480, hx27', hlen]) rfl (Nat.two_pow_pos 64) hx23 hx19
    rw [pubC_take1] at hF
    obtain ⟨hF1, hF2, hF3⟩ := hF
    refine ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hF3, hF2, hF1, by simp only [Tactic.rf]; exact hx24,
      by simp only [Tactic.rf]; exact hx25, by simp only [Tactic.rf]; exact hx20, by simp only [Tactic.rf]; exact hx21,
      by simp only [Tactic.rf]; exact hx27, ?_⟩
    simp only [Tactic.rf]
    exact srcF_F7 ha hlc1 (by have := hfrG.2; omega) hret1_14.2.1 hlim hT1.wc hT1.wq
      (hSE.keep fun b hb => hlow b (by
        unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb
        rw [hlen] at hb; omega))
      (by unfold Env.Live; have := hret1_14.1; rw [hnC] at this; omega)
      (.inr (by have := hfrG.1; rw [hnC] at this; omega))

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.d1C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.d1C
