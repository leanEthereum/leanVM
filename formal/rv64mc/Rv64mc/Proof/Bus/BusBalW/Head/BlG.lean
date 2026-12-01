/-
  Rv64mc.Proof.Bus.BusBalW.Head.BlG

  `Head.bl_okF` keeping the bus layouts' values: `bus_layout`'s functional contract sealed with its placements, their
  counts and their buffers (`bl_sealedG`, `BlPostG`: `BlPostF`'s and `SideV` at the result), and the run from the
  prologue (instruction 14) to the depth's check (instruction 52), to `AFB` (`AF`, `B3`, the depth's word) or to the
  error with the mirror failing (`XInvF 130`).

  ## Main definitions

  * `BlPostG`, `AFB`

  ## Main results

  * `bl_sealedG`, `bl_okG`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.B3

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime Rv64mc.Spec.Bus
open Rv64mc.Proof.Bus.BusBalT (BLA BaseM BlPre BlPost Ctx EInv AInv FInv XInv frs slot_post keep_low keep_lay lay_vec
  bs_slot slot_al blOk_keep fk_blk err_ok)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Bus.BusLayoutW (Ent fwW)
open Rv64mc.Proof.Bus.BusBalW.Mid (lays LiveE)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.Proof.Runtime.MemsetT (InWin)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- After `bus_layout`, sealed: `BlPostF`'s conjuncts and the layout's values at the result (`SideV`). -/
@[irreducible] def BlPostG (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (l : Model.LayoutRust) (base : Word) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  BlPost env ret top regs m r M' r' m' ∧
    m'.getMem (r .x10 + 48#64) =
      BitVec.ofNat 64 (Model.busLayoutRust (selB l base (r .x1)).1 (selB l base (r .x1)).2).depth ∧
    TrK env top M' m' ∧ SideV env m' (r .x10) (Model.busLayoutRust (selB l base (r .x1)).1 (selB l base (r .x1)).2)

/-- **The layout's values** from `bus_layout`'s functional post and its entry's `Ent`. -/
theorem sideV_of {r r' : Reg → Word} {M' m' : MachineState} {fw : List Nat} {bs : List BusBlock}
    (hE : Ent env M' r fw bs) (hP : BusLayoutW.PostF env fw bs r M' r' m') :
    SideV env m' (r .x10) (Model.busLayoutRust fw bs) := by
  obtain ⟨⟨-, l1, f1, -, l2, f2⟩, p1, p2, -⟩ := hP
  have e1 := hE.1
  have e2 := hE.2.2.2.2.1
  have e40 : m'.getMem (r .x10 + 40#64) = vecLen m' (r .x10 + 24#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
  refine ⟨p1, p2, by rw [l1, fw_len]; exact e1.symm, by rw [e40, l2, tab_len]; exact e2.symm, ?_, ?_⟩
  · rw [fw_len]
    rcases f1 with h | h
    · exact .inl (by omega)
    · exact .inr (by unfold Env.Fresh at h; unfold Env.Live; omega)
  · rw [tab_len]
    rcases f2 with h | h
    · exact .inl (by omega)
    · exact .inr (by unfold Env.Fresh at h; unfold Env.Live; omega)

/-- **`bus_layout`'s functional contract at its calls**, from `BlPreF` to `BlPostG`. -/
theorem bl_sealedG {p : Lprog (Op Reg) Reg} {j needB : Nat} (hbl : BusLayoutW.SpecF env p j needB)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (l : Model.LayoutRust) (base : Word) :
    HoldsT env p j needB (BlPreF env ret top regs m l base) (BlPostG env ret top regs m l base)
      (Spec.Whir.SretOut 56) (Stop := AbortStop) := by
  have hS := holdsT_sel (fun x : List ℕ × List BusBlock => hbl x.1 x.2) fun r _ => selB l base (r .x1)
  refine Isa.TContract.mono hS (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ?_)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold BlPreF at hcp
    obtain ⟨hb, hE⟩ := hcp
    refine ⟨⟨he, h2', h3', h4', ⟨?_, hE⟩, h6'⟩, hW'⟩
    unfold BlPre at hb
    obtain ⟨e2, l1, l2, al, hw, hbuf, hB⟩ := hb
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 56) l1 (by omega)
    unfold Rv64mc.Proof.Bus.BusLayoutT.PreT
    rw [← e2] at hoS
    exact ⟨hoS, hwS, al, hw, hbuf⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold BlPreF at hcp
    obtain ⟨hb, hE⟩ := hcp
    unfold BlPre at hb
    obtain ⟨e2, l1, l2, -, -, -, hB⟩ := hb
    have e2' : top' = top + 18446744073709550464#64 := hpre.1.1.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hV := sideV_of hE hP
    obtain ⟨hPT, -, -, hdep⟩ := hP
    unfold BlPostG BlPost
    unfold Rv64mc.Proof.Bus.BusLayoutT.PostT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 56) hO hB hlim
      hf hc hst (by omega) (by omega) fun a h => by unfold Spec.Whir.SretOut at h; exact h
    refine ⟨⟨b, k1, k2, hPT.1, hPT.2.1, hPT.2.2.2.1, hPT.2.2.2.2.1⟩, hdep, ?_, hV⟩
    have hnM := hB.1.1.2.1
    refine trK_frame hf (by omega) (by omega) hnM fun b hb => .inl ?_
    unfold Spec.Whir.SretOut InRange at hb
    omega

/-- **At the depth's check with the bus layouts' values**: `AF`, `B3` and `push`'s depth at `sp + 0x150` (the
    GKR's argument). -/
def AFB (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AF env a ret top regs m R M ∧ B3 env a top M ∧
    M.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth

set_option rv_sym.heap true in
/-- **From the prologue to the depth's check, with the bus layouts' values**: the three `bus_layout`s, then `AFB` or
    the error with the mirror failing. -/
theorem bl_okG (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 1152 + needB ≤ need)
    (hbl : BusLayoutW.SpecF env p L.busLayout.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, AFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E14F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  rintro R M ⟨⟨h2, h10, h11, h12, hB⟩, hTr⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hbl' := bl_sealedG (ret := ret) hbl hC.tO hlim hW.top_le a.l L.base
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hX := PLift.up hB
  have hCX := PLift.up hC
  have hAX := PLift.up hA
  have hTX := PLift.up hTr
  clear hB h2 h10 h11 h12 hC hA hTr
  rv_introT hR
  rv_symT hp stop [104, 130] with [hL, hlim, hwL, haL] using [hbl']
  · have hb := lay_vec hCX.down (by omega) hX.down (c := 24) (by omega) hCX.down.lay.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    have hBS := bs_slot hCX.down.tO hlim (c := 18446744073709550744#64) (v := M.getMem (regs .x11 + 160#64))
      (by decide) (by decide) (bs_slot hCX.down.tO hlim (c := 18446744073709550736#64)
        (v := M.getMem (regs .x11 + 152#64)) (by decide) (by decide)
        (bs_slot hCX.down.tO hlim (c := 18446744073709550728#64) (v := 0#64) (by decide) (by decide) hX.down))
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), ?_, ?_, hBS⟩
      · refine .inr ⟨?_, .inr (by tn), .inr ?_⟩
        · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
            (by tn)).1.inWindow hW
        · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]
        refine hb.2.2.mono ?_
        rw [BusBalT.next_slot hlim (by decide), BusBalT.next_slot hlim (by decide),
          BusBalT.next_slot hlim (by decide)]
    · show Ent env _ _ (selB a.l L.base (L.base + 124#64)).1 (selB a.l L.base (L.base + 124#64)).2
      rw [selB_0]
      have hLa := hAX.down.1.1.2.1
      refine ent_fw hlim h16 rfl rfl rfl (fw_words a.l hlim (by rdf) ?_ ?_) hLa.logMemory_lt hLa.logBytecode_lt
        (side_blk (off := 24) (by omega) hCX.down (by omega) hBS hX.down hLa.push)
      · rdf; rw [keep_lay hCX.down (by omega) hX.down (k := 152) (by decide)]; exact hLa.logMemory
      · rdf; rw [keep_lay hCX.down (by omega) hX.down (k := 160) (by decide)]; exact hLa.logBytecode
  · unfold BlPostG BlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret1_16
    have hb := lay_vec hCX.down (by omega) hret1_16.1.1 (c := 48) (by omega) hCX.down.lay.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inr ⟨?_, .inr (by tn), .inr ?_⟩, ?_,
        hret1_16.1.1⟩
      · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
          (by tn)).1.inWindow hW
      · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]; exact hb.2.2
    · show Ent env _ _ (selB a.l L.base (L.base + 160#64)).1 (selB a.l L.base (L.base + 160#64)).2
      rw [selB_1]
      have hLa := hAX.down.1.1.2.1
      have hF1 := hret1_16.1.2.1
      refine ent_fw hlim h16 rfl rfl rfl (fw_words a.l hlim ?_ ?_ ?_) hLa.logMemory_lt hLa.logBytecode_lt
        (side_blk (off := 48) (by omega) hCX.down (by omega) hret1_16.1.1 hret1_16.1.1 hLa.pull)
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
        rw [keep_lay hCX.down (by omega) hX.down (k := 152) (by decide)]; exact hLa.logMemory
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
        rw [keep_lay hCX.down (by omega) hX.down (k := 160) (by decide)]; exact hLa.logBytecode
  · unfold BlPostG BlPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret2_16
    have hb := lay_vec hCX.down (by omega) hret2_16.1.1 (c := 72) (by omega) hCX.down.lay.2.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inl rfl, ?_, hret2_16.1.1⟩
      rw [hb.1, hb.2.1]; exact hb.2.2
    · show Ent env _ _ (selB a.l L.base (L.base + 196#64)).1 (selB a.l L.base (L.base + 196#64)).2
      rw [selB_2]
      exact ent_count rfl (side_blk (off := 72) (by omega) hCX.down (by omega) hret2_16.1.1 hret2_16.1.1
        hAX.down.1.1.2.1.count)
  · unfold BlPostG BlPost at hret1_16 hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hret1_16 hret3_16
    have hdep : m1.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth := by
      have h := hret1_16.2.1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rw [h]
      show BitVec.ofNat 64 (Model.busLayoutRust (selB a.l L.base (L.base + 124#64)).1
        (selB a.l L.base (L.base + 124#64)).2).depth = _
      rw [selB_0]
    have hd : ¬ (pl a.l).depth < 64 := fun h => by
      have := (depth_lt hdep).2 h
      have := BitVec.le_def.1 hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine herr 130 (by unfold ErrPc; decide) _ _ ⟨⟨rfl, rfl, hret3_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    rw [g_eq]
    simp only [hd, ↓reduceIte]
  · unfold BlPostG BlPost at hret1_16 hret2_16 hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hret1_16 hret2_16 hret3_16
    have hdep : m1.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth := by
      have h := hret1_16.2.1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rw [h]
      show BitVec.ofNat 64 (Model.busLayoutRust (selB a.l L.base (L.base + 124#64)).1
        (selB a.l L.base (L.base + 124#64)).2).depth = _
      rw [selB_0]
    have hd : (pl a.l).depth < 64 := (depth_lt hdep).1 (BitVec.lt_def.1 hc)
    obtain ⟨⟨hB1, -, -, hL1⟩, -, hK1, hV1⟩ := hret1_16
    obtain ⟨⟨hB2, hF2, -, hL2⟩, -, hK2, hV2⟩ := hret2_16
    obtain ⟨⟨hB3, hF3, -, hL3⟩, -, hK3, hV3⟩ := hret3_16
    have hC := hCX.down
    have k := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hX.down hk
    have k1 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB1 hk
    have k2 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB2 hk
    have hK0 : TrK env top M (((M.setMem (top + 18446744073709550728#64) 0#64).setMem
        (top + 18446744073709550736#64) (M.getMem (regs .x11 + 152#64))).setMem (top + 18446744073709550744#64)
        (M.getMem (regs .x11 + 160#64))) :=
      trK_slot (trK_slot (trK_slot TrK.refl hlim (by decide) hnM) hlim (by decide)
        (by rw [BusBalT.next_slot hlim (by decide)]; exact hnM)) hlim (by decide)
        (by rw [BusBalT.next_slot hlim (by decide), BusBalT.next_slot hlim (by decide)]; exact hnM)
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, k (by decide), k (by decide), k (by decide), k (by decide),
      k1 (by decide), k1 (by decide), k2 (by decide), k2 (by decide),
      by rw [Tactic.rf_get_x10]; exact BitVec.lt_def.1 hc, hB3, ?_, ?_, ?_⟩,
      ⟨tr_step hAX.down hx2 hC (by omega) hX.down hTX.down.1 ((hK0.trans hK1).trans hK2 |>.trans hK3), rfl⟩,
      by rw [Tactic.rf_get_x10]; exact hdep, ?_⟩, ?_, ?_⟩
    · rw [← k (k := 40) (by decide)]
      exact blOk_keep (blOk_keep hL1 hret2_14.1 (fk_blk hF2 (by tn) (by tn) (.inl (by tn)))) hret3_14.1
        (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k1 (k := 64) (by decide)]
      exact blOk_keep hL2 hret3_14.1 (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k2 (k := 88) (by decide)]
      exact hL3
    · rw [g_eq]
      simp only [hd, ↓reduceIte]
    · have hV1' : SideV env m1 (BLA top 0)
          ((lays a.l)[0]'(by simp only [lays, List.length_cons, List.length_nil]; omega)) := by
        rw [bla_0]
        have h : SideV env m1 (top + 18446744073709550752#64) (Model.busLayoutRust
          (selB a.l L.base (L.base + 124#64)).1 (selB a.l L.base (L.base + 124#64)).2) := hV1
        rwa [selB_0] at h
      have hV2' : SideV env m2 (BLA top 1)
          ((lays a.l)[1]'(by simp only [lays, List.length_cons, List.length_nil]; omega)) := by
        rw [bla_1]
        have h : SideV env m2 (top + 18446744073709550808#64) (Model.busLayoutRust
          (selB a.l L.base (L.base + 160#64)).1 (selB a.l L.base (L.base + 160#64)).2) := hV2
        rwa [selB_1] at h
      have hV3' : SideV env m3 (BLA top 2)
          ((lays a.l)[2]'(by simp only [lays, List.length_cons, List.length_nil]; omega)) := by
        rw [bla_2]
        have h : SideV env m3 (top + 18446744073709550864#64) (Model.busLayoutRust
          (selB a.l L.base (L.base + 196#64)).1 (selB a.l L.base (L.base + 196#64)).2) := hV3
        rwa [selB_2] at h
      rw [bla_0] at hV1'
      rw [bla_1] at hV2'
      rw [bla_2] at hV3'
      have s0 := sideV_keep (sideV_keep hV1' (by tn) (fk_blk hF2 (by tn) (by tn) (.inl (by tn))) hret2_14.1
        fun b hb => hK2.2 b (.inl hb)) (by tn) (fk_blk hF3 (by tn) (by tn) (.inl (by tn))) hret3_14.1
        fun b hb => hK3.2 b (.inl hb)
      have s1 := sideV_keep hV2' (by tn) (fk_blk hF3 (by tn) (by tn) (.inl (by tn))) hret3_14.1
        fun b hb => hK3.2 b (.inl hb)
      intro j hj
      match j, hj with
      | 0, _ => rw [bla_0]; exact s0
      | 1, _ => rw [bla_1]; exact s1
      | 2, _ => rw [bla_2]; exact hV3'
    · rw [fk_blk (n := 8) hF3 (by tn) (by tn) (.inl (by tn)) _ (Nat.le_refl _) (by omega),
        fk_blk (n := 8) hF2 (by tn) (by tn) (.inl (by tn)) _ (Nat.le_refl _) (by omega)]
      exact hdep

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.bl_okG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.bl_okG
