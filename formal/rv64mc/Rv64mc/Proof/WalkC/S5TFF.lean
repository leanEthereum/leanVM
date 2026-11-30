/-
  Rv64mc.Proof.WalkC.S5TFF

  Part D of the tail of `walk`'s combined part `S5C`, its second push (template labels 494 to 524), `WalkB.d2bB`
  re-run with the functional fact: the clone's header copied (`CP`), the claims grown when full (`gwKC`,
  `CCsN.grow`), the second public claim (column `1`, the second clone as its point, the high line as its value)
  pushed, to `I524E` (`fin524E`: `ccsN_F7` and `f524E_of` at the push's memory, all of the public input's claims
  pushed).

  ## Main results

  * `fin524E`, `d2bC`
-/

import Rv64mc.Proof.WalkC.S5TFE

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS BaseM J494 F7 G1 G2 GwP GwQ sh48 cwin)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec W5F)
open Rv64mc.Proof.WalkB (CtxB SB5 XT5 nB5 cL5 cC5 cA5 cT5 cGr5 cMl5 J494B GwPB GwQB fitT push2B)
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

/-- **`F524E` after the second public claim's push**: `WalkT.push1` at the claims' length `l + 1`, the claim of
    column `1` at the clone's point (`ccsN_F7`), all of the public input's claims pushed, `f524E_of`. -/
theorem fin524E {ret top : Word} {regs : Reg → Word} {m Ms B S M1 : MachineState}
    {c0 q0 rq rn c q l a v16 v24 v32 v40 w : Word} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {g : Gh} {bus : Model.BusResultRust} {evs : List (List E × List E)} {tk : Model.TState} {ch : E} {nn : Nat}
    (hT : T5 env ret top regs m Ms c0 q0 rq rn B c q (l + 1#64) l) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlc : (l + 1#64).toNat < c.toNat) (ha : a = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat))
    (hv : VecT env S (top + 18446744073709551464#64) 16) (hn : (env.next S).toNat ≤ (env.next B).toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = S.getMem (top + 18446744073709551464#64))
    (e8 : B.getMem (top + 18446744073709551376#64) = S.getMem (top + 18446744073709551472#64))
    (e16 : v16 = S.getMem (top + 18446744073709551480#64)) (hw : w = l + 1#64 + 1#64)
    (hAl : PreAl env bc pi pf regs m) (hB1 : BaseM env ret top regs m M1)
    (hTr : TranscriptAt env M1 (tr top) tk) (hsep : Sep5 env bc top Ms c0 q0 rq rn g bus evs) (hgh : GhOk bc g)
    (hrun : RunEq bc pi pf (kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus
      (bus.claims ++ Model.tableClaimsRust evs ++ pubC pi ch nn) evs) tk)
    (hcc : CCsN env top B c q (l + 1#64) (bus.claims ++ Model.tableClaimsRust evs ++ (pubC pi ch nn).take 1))
    (hKF : KF top Ms M1 B) (hn1 : (env.next M1).toNat ≤ (env.next B).toNat)
    (hpt : EListAt B (S.getMem (top + 18446744073709551472#64)) ((pubPt ch nn).map Model.limbs))
    (hlv : env.Live B (S.getMem (top + 18446744073709551472#64)) (16 * nn))
    (hap : q.toNat + 48 * c.toNat ≤ (S.getMem (top + 18446744073709551472#64)).toNat ∨
      (S.getMem (top + 18446744073709551472#64)).toNat + 16 * nn ≤ q.toNat)
    (hcap : nn ≤ (S.getMem (top + 18446744073709551464#64)).toNat)
    (hcap63 : (S.getMem (top + 18446744073709551464#64)).toNat < 2 ^ 63)
    (h16 : S.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 nn) (h24 : v24 = 1#64)
    (h32 : v32 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch)).1)
    (h40 : v40 = (Model.limbs (pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch)).2) :
    F524E env bc pi pf top (F7 B top a v16 v24 v32 v40 w) := by
  subst hw
  obtain ⟨hTF, -⟩ := WalkT.push1 hT hC hH hlim hlc ha hv hn e0 e8 e16 rfl
  have hlay := env.layout
  have hnl := (env.next B).isLt
  have hnB : (env.next B).toNat ≤ env.heapEnd.toNat := hT.st.base.1.1.2.1
  have hq : q.toNat + 48 * c.toNat ≤ (env.next B).toNat := by
    rcases hT.st.cl.1 with h0 | ⟨-, h2', -⟩
    · omega
    · unfold Env.Live at h2'; omega
  have ea : a.toNat = q.toNat + 48 * (l + 1#64).toNat := by rw [ha]; exact toNat_add_ofNat (by omega)
  have hlen := pubPt_len ch nn
  have hK := keep5N_F7 (B := B) (top := top) (a := a) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40)
    (w := l + 1#64 + 1#64) (lo := 0) (hi := 2 ^ 64) (by omega) hnB hlim (Nat.zero_le _) (by omega)
  have hcc' := ccsN_F7 (cl := ⟨1, pubPt ch nn, pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2
    ch⟩) (v16 := v16) (v24 := v24) (v32 := v32) (v40 := v40) (w := l + 1#64 + 1#64) hcc ha hlc hq hnB hlim
    (by exact hpt) (by show env.Live B _ (16 * (pubPt ch nn).length); rw [hlen]; exact hlv)
    (by show _ ∨ _ + 16 * (pubPt ch nn).length ≤ _; rw [hlen]; exact hap) e0 e8
    (by show (pubPt ch nn).length ≤ _; rw [hlen]; exact hcap) hcap63
    (by show v16 = BitVec.ofNat 64 (pubPt ch nn).length; rw [hlen, e16, h16]) h24 (Nat.one_lt_two_pow (by decide))
    h32 h40
  rw [pubC_take2] at hcc'
  exact f524E_of hC hAl hlim hTF.st hB1 hTr (hn1.trans hK.1) (kf_F7 hKF (by omega)) hsep hgh hrun hcc' hTF.wc
    hTF.wq hTF.wl hTF.w28 hTF.w30

set_option hygiene false in
/-- The window and alignment side goals of the second claim's stores, in either branch of the grow test. -/
local macro "wside2C" : tactic => `(tactic| first
  | (have hT := hX.down.1
     have hlc : (l + 1#64).toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
       hc (by rw [h20, hT.wc]; exact BitVec.eq_of_toNat_eq e)
     rw [show R .x18 + (R .x20 <<< 5 + R .x20 <<< 4) = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat) by
       rw [h18, h20, sh48]]
     first
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).1
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).2
       | exact (cwin hT.st hend hlc).2.1
       | exact (cwin hT.st hend hlc).2.2)
  | (unfold GwQC at hret1_16
     obtain ⟨hret1_16, -, -⟩ := hret1_16
     unfold GwQB GwQ at hret1_16
     obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, -⟩, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
       q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) by rw [hT1.wq, h20, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

/- One executor run through the copies, the grow and the claim's seven stores, then the two branches' closing (each
   claim store's window, the push, `I524E`) exceed the default heartbeats, as `WalkB.d2bB`'s; the limit is about 1.5
   times the use measured with `#count_heartbeats` under `Elab.async false` (352848). -/
set_option maxHeartbeats 530000 in
set_option rv_sym.heap true in
/-- **Part D, labels 494 to 523, functionally and with no abort**: from `J494C`, the clone's header copied, the
    claims grown when full, the second public claim pushed, the length `l + 2` stored, to `I524E`. -/
theorem d2bC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hAl : PreAl env bc pi pf regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (gE : Goes env p i Q ret top rest regs m 1048 (I524E bc pi pf)) :
    Goes env p i Q ret top rest regs m 988 (J494C Ms c0 q0 rq rn La bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, hb, hV, c, q, l, hT, h20, h18⟩, hPL, h480, hlb, hXT⟩, hF⟩
  obtain ⟨g, bus, evs, tk, M1, ch, nn, hrun, hgh, hsep, hTr, hB1, hn1, hKF, hcc, hx27, hx23, hx19, hcap, hPt⟩ := hF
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
  have hgo' := gwKC (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5 + cC5 + cMl5) hgo hC hH hlim htop hal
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
  have hY := PLift.up (And.intro hPL (And.intro h480 (And.intro hlb (And.intro hX3 (And.intro hfit hSB)))))
  have hZ := PLift.up (And.intro hcc (And.intro hKF (And.intro hn1 (And.intro hx27 (And.intro hx23 (And.intro hx19
    (And.intro hcap hPt)))))))
  clear hT hb hV hT1' hT2 hT3 n3 hXT hX3 hPL h480 hlb hfit hSB hcc hKF hn1 hx27 hx23 hx19 hcap hPt
  rv_introT hR'
  rv_symT hp stop [1048] with [hL, hlim] using [hgo']
  iterate 12 wside2C
  all_goals obtain ⟨hPL, h480, hlb, hX3, hfit, hSB⟩ := hY.down
  · obtain ⟨hT, -, hV, hT3, n3⟩ := hX.down
    obtain ⟨hcc, hKF, hn1, hx27, hx23, hx19, hcap, ⟨hPE, hPLv, hPap⟩⟩ := hZ.down
    have hlc : (l + 1#64).toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [h20, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    have ha : R .x18 + (R .x20 <<< 5 + R .x20 <<< 4) = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by
      rw [h18, h20, sh48]
    obtain ⟨ep, ec⟩ := vp152 M top
    rw [hT.wc, hT.wq] at hPap
    rw [ep] at hPE hPLv hPap
    rw [ec] at hcap
    have hnC : env.next (CP M top) = env.next M := n3
    have hlen := pubPt_len ch nn
    have hx27' : R .x27 = BitVec.ofNat 64 nn := ofNat_of_toNat hx27
    have hn30 : nn ≤ 30 := by have := hPL.2.1; rw [hx27] at this; exact this
    have hlow : ∀ b : Word, b.toNat < (env.next M).toNat → (CP M top).getMem b = M.getMem b :=
      fun b hb => cp_get (by omega) (.inl (by omega))
    have hPLv' := hPLv
    unfold Env.Live at hPLv'
    refine gE _ _ ⟨push2B hT3 hC hH hlim hlc ha hV (by rw [n3]) ?_ ?_ rfl ?_ hRS rfl h8 ?_ rfl hSB
      (hX3.mono (by unfold cT5 cA5; omega)) hlb hPL rfl ?_,
      fin524E hT3 hC hH hlim hlc ha hV (by rw [n3]) ?_ ?_ rfl ?_ hAl hB1 hTr hsep hgh hrun
        (hcc.keep (cp_keep hlim hnx0)) (cp_kf hKF (by omega)) (by rw [hnC]; exact hn1) ?_ ?_ ?_ ?_ ?_ ?_ rfl hx23
        hx19⟩
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [WalkT.g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [h480]
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · refine hPE.keep fun b hb => hlow b ?_
      unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb; rw [hlen] at hb; omega
    · unfold Env.Live; rw [hnC]; omega
    · rcases hPap with h0 | h0
      · omega
      · exact .inl h0
    · rw [hcap, hx27]
    · rw [hcap, hx27]; omega
    · rw [h480, hx27']
  · obtain ⟨hT, hb, -, hT3, n3⟩ := hX.down
    have e := congrArg BitVec.toNat hc
    rw [h20, hT.wc] at e
    unfold GwPB GwP
    refine ⟨⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩, hX3, ?_,
      hfit _ (cA5 + cGr5 + cC5 + cMl5) _ (by have := hX3.nx; omega) (by unfold cT5; omega)⟩
    rw [← e]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iterate 12 wside2C
  · obtain ⟨hT, -, hV, -, n3⟩ := hX.down
    unfold GwQC at hret1_16
    obtain ⟨hret1_16, hfrG, hwG⟩ := hret1_16
    unfold GwQB GwQ at hret1_16
    obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, hk1⟩, hXg⟩ := hret1_16
    have hn1' := hret1_14.1
    rw [n3] at hn1'
    have ha : m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
        q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by rw [hT1.wq, h20, sh48]
    rw [hT1.wq] at hXg
    obtain ⟨hcc, hKF, hn1, hx27, hx23, hx19, hcap, ⟨hPE, hPLv, hPap⟩⟩ := hZ.down
    rw [hT1.wc, hT1.wq] at hfrG
    have hnl := (env.next M).isLt
    have hlen := pubPt_len ch nn
    obtain ⟨ep, ec⟩ := vp152 M top
    rw [ep] at hPE hPLv
    rw [ec] at hcap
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
    have hx27' : R .x27 = BitVec.ofNat 64 nn := ofNat_of_toNat hx27
    have hn30 : nn ≤ 30 := by have := hPL.2.1; rw [hx27] at this; exact this
    have hPLv' := hPLv
    unfold Env.Live at hPLv'
    have hccG : CCsN env top m1 c' q' (l + 1#64)
        (bus.claims ++ Model.tableClaimsRust evs ++ (pubC pi ch nn).take 1) :=
      (hcc.keep (cp_keep hlim hnx0)).grow hlc1.le hfrG (fun j hj o ho ho8 => by
        rw [← hT1.wq]; exact hwG j hj o ho ho8) hbel
    refine gE _ _ ⟨push2B hT1 hC hH hlim hlc1 ha hV hn1' ?_ ?_ ?_ ?_ hRS rfl h8 ?_ rfl hSB
      (hXg.mono (by unfold cT5 cA5; omega)) hlb hPL rfl ?_,
      fin524E hT1 hC hH hlim hlc1 ha hV hn1' ?_ ?_ ?_ ?_ hAl hB1 hTr hsep hgh hrun hccG
        ((cp_kf hKF (by omega)).frame fun b hb => hkk b (by unfold W5F TW at hb; omega)
          (by unfold W5F TW at hb; omega) (by unfold W5F TW at hb; omega))
        (hn1.trans hn1') ?_ ?_ ?_ ?_ ?_ ?_ rfl hx23 hx19⟩
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [WalkT.g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq, h480]
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · refine hPE.keep fun b hb => hlow b ?_
      unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb; rw [hlen] at hb; omega
    · unfold Env.Live; have := hret1_14.1; rw [hnC] at this; omega
    · exact .inr (by have := hfrG.1; rw [hnC] at this; omega)
    · rw [hcap, hx27]
    · rw [hcap, hx27]; omega
    · rw [h480, hx27']

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.fin524E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.fin524E

/-- info: 'Rv64mc.Proof.WalkC.d2bC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.d2bC
