/-
  Rv64mc.Proof.WalkC.S5TFC

  Part C of the tail of `walk`'s combined part `S5C` (template labels 382 to 415), `WalkB.c1B` re-run with the
  functional fact: from `I382C`, `Sponge::sample` (the challenge, the transcript sampled, `TranscriptAt.through`),
  `Digest::halves` (the public input's halves), `committed(0)` (its `Err` refusing column `0` of the functional
  layout: the rest of the run fails, `X192C`; its `Ok`: the rest of the run is `kKec` with the public claims,
  `rpub_some`), to `J416C`.

  ## Main results

  * `c1C`
-/

import Rv64mc.Proof.WalkC.S5TFJ

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS I382 J416 X192)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec kPub FrF)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (CtxB SB5 XT5 XL5 nB5 cL5 cC5 J416B I382B SaPB SaQB HvPB HvQB CmPB CmQB pub_res)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))


/-- `committed`'s result `Ok` (tag `0`): some placement, its variables at `+ 8`. -/
theorem res_ok {M : MachineState} {a : Word} {o : Option Model.PlacementRust}
    (h : Spec.Layout.ResultPlacementAt M a o) (h0 : M.getMem a = 0#64) :
    ∃ q, o = some q ∧ M.getMem (a + 8#64) = BitVec.ofNat 64 q.variableCount := by
  cases o with
  | none =>
    simp only [Spec.Layout.ResultPlacementAt, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Err.tag,
      BitVec.add_zero] at h
    rw [h0] at h
    exact absurd h.1 (by decide)
  | some q =>
    simp only [Spec.Layout.ResultPlacementAt, Layouts.ResultPlacement.Ok.f0, Layouts.Placement.variables] at h
    exact ⟨q, rfl, h.2.1⟩

/-- `committed`'s result not `Ok`: no placement. -/
theorem res_err {M : MachineState} {a : Word} {o : Option Model.PlacementRust}
    (h : Spec.Layout.ResultPlacementAt M a o) (h0 : ¬ M.getMem a = 0#64) : o = none := by
  cases o with
  | none => rfl
  | some q =>
    simp only [Spec.Layout.ResultPlacementAt, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Ok.tag,
      BitVec.add_zero] at h
    exact absurd h.1 h0

/-- A call from `sp top` keeps a word at or above `sp top` outside its `out`. -/
theorem callK {top b : Word} {out : Word → Prop} {X Y : MachineState} (hf : env.Frame (sp top) out X Y)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hb : top.toNat - 1264 ≤ b.toNat) (ho : ¬ out b) :
    Y.getMem b = X.getMem b :=
  hf.getMem_above (by rw [show (sp top).toNat = top.toNat - 1264 by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega]; omega)
    (by rw [show (sp top).toNat = top.toNat - 1264 by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega]; omega) ho

/-- An `InRange` at `top + c` as numbers. -/
theorem inR {top a b : Word} {n k : Nat} (h : InRange a n b) (ha : a.toNat = top.toNat - k) :
    top.toNat - k ≤ b.toNat ∧ b.toNat < top.toNat - k + n := by
  unfold InRange at h; omega

/-- **Part C, labels 382 to 415, functionally and with no abort**: from `I382C` through `sample`, `halves` and
    `committed` to `J416C`, or `X192C`. -/
theorem c1C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needH needC : Nat} (hnS : 1264 + needS ≤ need) (hnH : 1264 + needH ≤ need)
    (hnC : 1264 + needC ≤ need)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaF : Sample.spec env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (WalkT.HvSafePre env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hhvF : Rv64mc.Spec.Hash.DigestHalves.spec env p L.halves.idx needH)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (h2 : regs .x2 = top) (hC : Ctx env top regs m) (hAl : PreAl env bc pi pf regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL)
    (g192 : Goes env p i Q ret top rest regs m 384 (WalkW.X192W bc pi pf))
    (gJ : Goes env p i Q ret top rest regs m 832 (J416C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, h22, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8⟩, hlb, hXL⟩, hFL⟩
  obtain ⟨g, bus, evs, tk, ⟨hrun, hTs⟩, hgh, -, hsep, -, hpw, hcc⟩ := hFL
  rw [hc8, hd0, hd8] at hcc
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hnmM : (env.next m).toNat ≤ (env.next M).toNat := hS.base.1.1.1
  have hccN := hcc.toN hlim hnM
  -- the transcript at `M`, from the loop's first state
  have hRl := hS.rel
  have hnm := hSB.nm
  have hMm : ∀ b : Word, b.toNat < (env.next m).toNat → Ms.getMem b = m.getMem b := fun b hb =>
    (hRl.2.1 b (by omega) (by rcases hH.1 with h0 | h0 <;> omega)).symm.trans (base_below hS.base hC hlim b hb)
  have hT : TranscriptAt env M (tr top) tk :=
    trAt_keepK hC hAl hSB.p328 hMm (fun b hb ho => (hRl.2.2.1 b hb).symm.trans (base_above hS.base hlim b hb ho))
      hlim hTs hRl.1 (fun b hb => hRl.2.1 b (by omega) (by rcases hH.1 with h0 | h0 <;> omega))
      (fun b hb _ => hRl.2.2.1 b hb) fun b h1 h2' => hpw b (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have e70 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hT0 : T5 env ret top regs m Ms c0 q0 rq rn (M.setMem (top + 18446744073709550464#64) (R .x18)) c q l l := by
    refine ⟨WalkT.St5.frame hS hC hH hlim (by rw [e70]; omega) (by rw [e70]; omega) (.inl (by rw [e70]; omega))
      (by unfold W5; rw [e70]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne,
        ne_eq, BitVec.add_right_inj, not_false_eq_true]
    exacts [h28, h30, h18, hc8, hd0, hd8]
  rw [hd0, hd8] at hXL
  rw [hd8] at hlb
  have hX0 : XT5 env top La q l (nB5 env Ms) (M.setMem (top + 18446744073709550464#64) (R .x18)) :=
    ((XT5.ofXL hXL).frame hS hlim (by rw [e70]; omega) (by rw [e70]; omega)).mono (by
      unfold nB5 cL5; have := Nat.mul_le_mul_left cC5 hlb; omega)
  -- the functional facts at the store's memory
  have ne70 : ∀ b : Word, b.toNat ≠ top.toNat - 1152 →
      (M.setMem (top + 18446744073709550464#64) (R .x18)).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e70]; exact hb))
  have hT0F : TranscriptAt env (M.setMem (top + 18446744073709550464#64) (R .x18)) (tr top) tk :=
    trAt_keepO hC hAl hS.base hlim hT (by unfold Env.next; rw [ne70 _ (by omega)])
      (fun b hb => ne70 b (by omega)) (fun b hb _ => ne70 b (by omega)) fun b h1 h2' => ne70 b (by omega)
  have hSp0 : SpongeAt (M.setMem (top + 18446744073709550464#64) (R .x18)) (tr top) tk.sponge := by
    have := hT0F.sponge
    simpa only [Layouts.Transcript.sponge, BitVec.add_zero] using this
  have hcc0 : CCsN env top (M.setMem (top + 18446744073709550464#64) (R .x18)) c q l
      (bus.claims ++ Model.tableClaimsRust evs) :=
    hccN.keep (keep5N_set (Tactic.ne_of_toNat (by rw [e70]; omega)) (by rw [e70]; omega) (.inr (by rw [e70]; omega)))
  have hw0 : ∀ b, WalkW.W5F top b → (M.setMem (top + 18446744073709550464#64) (R .x18)).getMem b = Ms.getMem b :=
    fun b hb => (ne70 b (by unfold WalkW.W5F at hb; omega)).trans (hpw b (pw_of_w5f hb))
  have hsa' := saKC (L := La) (n := nB5 env Ms) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l)
    (l0 := l) hsa hsaF hC hH hlim tk.sponge
  have hhv' := hvKC (L := La) (n := nB5 env Ms) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l)
    (l0 := l) hhv hhvF hC hH hlim htop hal pi
  have hcm' := cmKC (L := La) (n := nB5 env Ms) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l)
    (l0 := l) hcmF hcmW hC hH hlim htop hal g.layout
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT0.st.base.1.2.2.1
  have hnx0 := hT0.st.base.1.1.2.1
  have hX := PLift.up (And.intro hT0 hX0)
  have hY := PLift.up (And.intro hSB hlb)
  have hZ := PLift.up (And.intro hT0F (And.intro hSp0 (And.intro hcc0 (And.intro hw0 (And.intro hrun
    (And.intro hgh hsep))))))
  clear hS hT0 hX0 h28 h30 hc8 hd0 hd8 hXL hSB hlb hT0F hSp0 hcc0 hw0 hrun hgh hsep hT hTs hccN hcc hpw hMm hRl
  rv_introT hR'
  rv_symT hp stop [832, 384] with [hL, hlim] using [hsa', hhv', hcm']
  · unfold SaPC
    exact ⟨by unfold SaPB WalkT.SaP; exact ⟨⟨rfl, rfl, hX.down.1⟩, hX.down.2⟩, hZ.down.2.1⟩
  · unfold SaQC SaQB WalkT.SaQ at hret1_16; exact hret1_16.1.1.st.base.1.1.2.1
  · unfold SaQC SaQB WalkT.SaQ at hret1_16
    unfold HvPC
    have hB1 := hret1_16.1.1.st.base
    have hO := hAl.1.2.2.2.2.1
    rw [h2] at hO
    have hn1 : (env.next m).toNat ≤ (env.next m1).toNat := hB1.1.1.1
    have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
    have hD := digest_keep hC hAl h2 hB1 hlim hal
    rw [← h22] at hD hO
    refine ⟨by unfold HvPB WalkT.HvP; exact ⟨⟨rfl, rfl, h22, hret1_16.1.1⟩, hret1_16.1.2⟩, hD, ?_⟩
    show env.Owned m1 (top + 18446744073709550352#64) (R .x22) Layouts.Digest.byteSize
    unfold Env.Owned at hO ⊢
    simp only [Layouts.Digest.byteSize] at hO ⊢
    exact ⟨hO.1.imp (fun h => by omega) (fun h => by rw [esp]; omega), hO.2⟩
  · unfold HvQC HvQB WalkT.HvQ at hret2_16; exact hret2_16.1.1.st.base.1.1.2.1
  · unfold HvQC HvQB WalkT.HvQ at hret2_16
    unfold SaQC SaQB WalkT.SaQ at hret1_16
    unfold CmPC
    refine ⟨by
      unfold CmPB
      exact ⟨rfl, rfl, rfl, rfl, rfl, hret2_16.1.1, hret2_16.1.2, bcL,
        hY.down.1.lay _ (WalkB.RelB.of_rl (by omega) hret2_16.1.1.st.rel)⟩, ?_⟩
    obtain ⟨-, -, -, hw0, -, -, hsep⟩ := hZ.down
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
    refine ⟨bc, (hsep m2 hret2_16.1.1.st.rel fun b hb => ?_).1.1⟩
    unfold WalkW.W5F at hb
    rw [callK hret2_14 hlim (by omega) fun ho => by
        have := inR (k := 560) ho es; simp only [Layouts.E.byteSize] at this; omega,
      callK hret1_14 hlim (by omega) fun ho => by
        have := inR (k := 1112) ho etr; simp only [Layouts.Sponge.byteSize] at this; omega]
    exact hw0 b hb
  · unfold CmQC CmQB at hret3_16
    obtain ⟨⟨hT3, hX3, hRes⟩, hResG⟩ := hret3_16
    have hP := pub_res hY.down.1.ok hRes hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hP
    refine gJ _ _ ⟨⟨⟨rfl, h8, c, q, l, hT3, h25⟩, hP, ?_, ?_⟩, ?_⟩
    · rw [hT3.wl]; exact hY.down.2
    · rw [hT3.wq, hT3.wl]; exact hX3
    unfold HvQC HvQB WalkT.HvQ at hret2_16
    unfold SaQC SaQB WalkT.SaQ at hret1_16
    obtain ⟨hT0F, -, hcc0, hw0, hrun, hgh, hsep⟩ := hZ.down
    obtain ⟨pG, hpG, hv8⟩ := res_ok hResG hc
    have hcom : g.layout.committed 0 = some pG := hpG
    obtain ⟨lm, hbl⟩ := hgh.1
    have h30 := placement0_le hbl hcom
    have e12 : (MachineState.getMem m3 (top + 18446744073709551064#64)).toNat = pG.variableCount := by
      rw [show top + 18446744073709551064#64 = top + 18446744073709551056#64 + 8#64 by
        rw [BitVec.add_assoc]; rfl, hv8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpos : 0 < pG.variableCount := by rw [← e12]; exact hP.1
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have esp : (sp top).toNat = top.toNat - 1264 := by tn
    have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
    have o1 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = tr top → Sample.Out r X a →
        top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784 := fun r X a e ha => by
      unfold Sample.Out at ha; rw [e] at ha
      have := inR (k := 1112) ha etr; simp only [Layouts.Sponge.byteSize] at this; omega
    have o2 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551056#64 →
        Spec.Hash.DigestHalves.Out r X a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 528 :=
      fun r X a e ha => by
        unfold Spec.Hash.DigestHalves.Out at ha; rw [e] at ha
        have := inR (k := 560) ha es; simp only [Layouts.E.byteSize] at this; omega
    have o3 : ∀ (r : Reg → Word) (X : MachineState) a, r .x10 = top + 18446744073709551056#64 →
        Spec.Layout.Committed.Out r X a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun r X a e ha => by
        unfold Spec.Layout.Committed.Out at ha; rw [e] at ha
        have := inR (k := 560) ha es; simp only [Layouts.ResultPlacement.byteSize] at this; omega
    have k21 : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 528 ≤ b.toNat) →
        m2.getMem b = m1.getMem b := fun b h1 h2' =>
      callK hret2_14 hlim h1 fun ho => by have := o2 _ _ b rfl ho; omega
    have k32 : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
        m3.getMem b = m2.getMem b := fun b h1 h2' =>
      callK hret3_14 hlim h1 fun ho => by have := o3 _ _ b rfl ho; omega
    have hB1 := hret1_16.1.1.st.base
    have hPS : ProofSafe env (M.setMem (top + 18446744073709550464#64) (R .x18)) (sp top) (tr top) := by
      have h := hX.down.1.st.base.2.2.1.2
      unfold ProofSafe proofAddr Env.Live
      simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize] at h ⊢
      rcases h.1 with h' | h'
      · exact .inl h'
      · exact .inr h'
    have hSp1 : SpongeAt m1 (tr top + BitVec.ofNat 64 0) tk.sponge.sample.2 := by
      rw [BitVec.add_zero]; exact hret1_16.2.2.2
    have hT1 : TranscriptAt env m1 (tr top) { tk with sponge := tk.sponge.sample.2 } :=
      hT0F.through (top := sp top) hSp1 (by simp only [Layouts.Transcript.byteSize]; omega) (by rw [esp, etr]; omega)
        hPS hret1_14.1 hnx0 (by rw [esp]; omega) fun b hb1 hb2 => by
          rcases hb2 with hb2 | hb2
          · exact hret1_14.getMem_below_next hnx0 hb2 fun ho => by
              have := o1 _ _ b rfl ho; have := hlay; omega
          · exact hret1_14.getMem_above (by rw [esp]; omega) hb2 fun ho => hb1 ho
    have hK01 : Keep5N env top (M.setMem (top + 18446744073709550464#64) (R .x18)) m1
        (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) :=
      keep5N_frame hret1_14 hnx0 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => by
        have := o1 _ _ a rfl ha; omega
    have hK12 : Keep5N env top m1 m2 (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) :=
      keep5N_frame hret2_14 hB1.1.1.2.1 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => by
        have := o2 _ _ a rfl ha; omega
    have hK23 : Keep5N env top m2 m3 (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) :=
      keep5N_frame hret3_14 hret2_16.1.1.st.base.1.1.2.1 (by rw [esp]; omega) (by rw [esp]; omega) fun a ha => by
        have := o3 _ _ a rfl ha; omega
    refine ⟨g, bus, evs, _, m1, tk.sponge.sample.1, pG.variableCount, rpub_some hrun hcom hpos, hgh, hsep, hT1,
      hB1, hret2_14.1.trans hret3_14.1, ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_, ?_⟩
    · unfold WalkW.W5F at hb
      rw [k32 b (by omega) (by omega), k21 b (by omega) (by omega),
        callK hret1_14 hlim (by omega) fun ho => by have := o1 _ _ b rfl ho; omega]
      exact hw0 b (by unfold WalkW.W5F; omega)
    · unfold TW at hb
      rw [k32 b (by omega) (by omega), k21 b (by omega) (by omega)]
    · rw [hT3.wc, hT3.wq, hT3.wl, List.take_zero, List.append_nil]
      exact ((hcc0.keep hK01).keep hK12).keep hK23
    · obtain ⟨-, e1, e2, -⟩ := hret1_16
      obtain ⟨-, d1, d2⟩ := hret2_16
      simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at d1 d2
      exact ⟨e1, e2, d1.1, d1.2, d2.1, d2.2, e12⟩
  · unfold CmQC CmQB at hret3_16
    obtain ⟨⟨hT3, -, -⟩, hResG⟩ := hret3_16
    rw [h8]
    exact g192 _ _ ⟨WalkT.x192_err hT3.st hH hC hlim rfl,
      retW_err3J rfl (rpub_none hZ.down.2.2.2.2.1 (res_err hResG hc))⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.c1C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.c1C
