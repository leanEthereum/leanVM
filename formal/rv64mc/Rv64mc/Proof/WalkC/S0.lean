/-
  Rv64mc.Proof.WalkC.S0

  `walk`'s combined part `S0` (template labels 28 to 46): `WalkB.s0aB`'s run with no abort, `Transcript::new` called
  by its no-abort contract (`WalkB.newSealedB`) and its partial functional one (`Spec.Transcript.New.spec`) at once
  (`HoldsT.of_holds`), so that the transcript at `tr top` is also the Model's `t0` (`F23`, as `WalkW.s0W`).

  ## Main definitions

  * `NewPostC`

  ## Main results

  * `newSealedC`, `s0C`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.S0

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Goes Ctx Agree BcT NewPre agree_entry sp tr slots)
open Rv64mc.Proof.Transcript.TranscriptReprT (ProofT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.WalkW (I23W digestAt_keep owned_iv tState_new_eq)
open Rv64mc.Proof.WalkB (TnPreB TnGround NewPostB newSealedB streamPlaced_of bcB_keep)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Transcript::new`'s no-abort postcondition at `walk`'s call and the transcript at `tr top` the Model's `t`,
    sealed. -/
@[irreducible] def NewPostC (env : Env) (top : Word) (regs : Reg → Word) (M1 : MachineState) (t : Model.TState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  NewPostB env top regs M1 r M r' M' ∧ TranscriptAt env M' (tr top) t

/-- **`Transcript::new`'s no-abort and partial contracts at `walk`'s call**, the proof and the two digests read in
    the memory `M1` it sees. -/
theorem newSealedC {p : Lprog (Op Reg) Reg} {j needN : Nat}
    (hnew : HoldsT env p j needN (TnPreB env) (fun regs m r' m' => Transcript.TranscriptNewT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0) (Spec.Whir.SretOut Layouts.Transcript.byteSize))
    (hg : TnGround env p j needN) (hnewF : Spec.Transcript.New.spec env p j needN)
    {top : Word} {regs : Reg → Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hbc : BcT env M1 top (regs .x11)) (hpT : ProofT env M1 (regs .x13))
    (hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize)
    (wI : inWindow (regs .x12) Layouts.Digest.byteSize = true)
    (oI : OffStack env top (regs .x12) Layouts.Digest.byteSize)
    (hsp : (M1.getMem (regs .x13 + 0x10#64)).toNat = 0 ∨
      Placed env M1 (M1.getMem (regs .x13 + 8#64)) (16 * (M1.getMem (regs .x13 + 0x10#64)).toNat))
    (hdO : env.Owned M1 top (regs .x12) Layouts.Digest.byteSize)
    {pf : Proof} {iv d : Digest} (hP : ProofAt env M1 (regs .x13) pf)
    (hiv : DigestAt M1 (regs .x11 + 32#64) (Model.digestBits iv)) (hd : DigestAt M1 (regs .x12) (Model.digestBits d)) :
    HoldsT env p j needN (NewPre top regs M1) (NewPostC env top regs M1 (Model.TState.new pf iv d true))
      (Spec.Whir.SretOut Layouts.Transcript.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (newSealedB hnew hg hlim htop hal hbc hpT hpO wI oI hsp) (hnewF pf iv d)
  have hbO : env.Owned M1 top (regs .x11 + 32#64) Layouts.Digest.byteSize := owned_iv hbc.2.2.1
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨hcp, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NewPre at hcp
    obtain ⟨e2, e10, e11, e12, e13, rfl⟩ := hcp
    have hnx := h4'
    unfold Spec.Transcript.New.Pre
    rw [e10, e11, e12, e13, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Digest.byteSize, Layouts.Transcript.byteSize] at hpO hbO hdO oI ⊢
    unfold InFrame Apart Safe Env.Live
    rw [esp, etr]
    refine ⟨hP, hiv, hd, ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hbO.1 with h | h <;> omega
    · unfold OffStack at oI; omega
    · rcases hpO.1 with h | h <;> omega
    · rcases hbO.1 with h | h <;> omega
    · rcases hdO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NewPre at hcp
    unfold NewPostC
    unfold Spec.Transcript.New.Post at hP2
    rw [hcp.2.1] at hP2
    exact ⟨hP1, hP2⟩

/-- **`S0C`**: from `I14C` (the prologue done), `Transcript::new` with no abort and the transcript `t0`, then
    `I23C`. -/
theorem s0C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need)
    (hnew : HoldsT env p L.new.idx needN (TnPreB env)
      (fun regs m r' m' => Transcript.TranscriptNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) (Spec.Whir.SretOut Layouts.Transcript.byteSize))
    (hg : TnGround env p L.new.idx needN) (hnewF : Spec.Transcript.New.spec env p L.new.idx needN) :
    S0C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC _ hPA _ houts R M hI
  have g23 : Goes env p i Q ret top rest regs m 46 (I23C bc pi pf) := houts (46, I23C) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, h10, h11, h12, h13, hM⟩, hnM, hbB, hsp⟩, hab⟩ := hI
  have hA := agree_entry hM hC (by omega) hab
  have hbc := hC.bc.keep hA
  have hpT := WalkT.ProofT.keep hC.pT hC.pO hA
  have hpO := hA.owned_keep hC.pO
  have hpM := WalkT.OpeningsT.keep hC.pM hC.pO hA
  obtain ⟨⟨-, -, hOB, hBC, hOD, hDA, hOP, hPB, -, -, -⟩, -⟩ := hPA
  rw [h2] at hOB hOD hOP
  have h8 : top.toNat % 8 = 0 := by omega
  have hivM : DigestAt M (regs .x11 + 32#64) bc.fiatShamirIv := digestAt_keep hA (owned_iv hOB) h8 hBC.iv
  have hdM : DigestAt M (regs .x12) pi := digestAt_keep hA hOD h8 hDA
  have hPM : ProofAt env M (regs .x13) pf :=
    ProofAt.keep ⟨hA.next, hA.below⟩ ⟨hOP.2, hPB.stream, hPB.openings⟩ fun b hb => hA.owned hOP b hb.1 hb.2
  obtain ⟨iv, hiv⟩ := Model.exists_digestBits (b := bc.fiatShamirIv) hivM.1
  obtain ⟨d, hd⟩ := Model.exists_digestBits (b := pi) hdM.1
  rw [← hiv] at hivM
  rw [← hd] at hdM
  have hnew' := newSealedC hnew hg hnewF (regs := regs) (M1 := M) hlim hW.top_le hal hbc hpT hpO hC.wI
    ((show OffStack env top (regs .x12) 32 from hC.oI)) hsp (hA.owned_keep hOD) hPM hivM hdM
  rw [tState_new_eq hiv hd] at hnew'
  clear hivM hdM hPM hOB hBC hOD hDA hOP hPB hiv hd
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
      R .x12 = regs .x12 ∧ R .x13 = regs .x13 := ⟨hR, h10, h11, h12, h13⟩
  clear hR h10 h11 h12 h13 houts hab
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [46] with [hL, hlim] using [hnew']
  · unfold NewPre; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hpost := hret1_16
    unfold NewPostC NewPostB at hpost
    obtain ⟨⟨hT, hO, h328, hG, hN⟩, hTF⟩ := hpost
    have etr : (top + 18446744073709550504#64).toNat = top.toNat - 1112 := by tn
    have hout : ∀ (r : Reg → Word) a, r .x10 = top + 18446744073709550504#64 →
        Spec.Whir.SretOut Layouts.Transcript.byteSize r M a →
        top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 752 ≤ top.toNat := fun r a e ha => by
      simp only [Spec.Whir.SretOut, InRange, e, Layouts.Transcript.byteSize] at ha
      omega
    obtain ⟨hM1, -⟩ := hM.call_at slots (by omega) hlim esp hret1_14 (fun a ha => by have := hout _ a rfl ha; omega)
      (Tactic.frame_above_out hret1_14 (by omega)) hret1_17 hret1_15
    have hA1 : Agree env top M m1 := Agree.of_frame hret1_14 (by omega) (by omega) hnx fun a ha => by
      have := hout _ a rfl ha; omega
    refine g23 _ _ ⟨⟨⟨⟨rfl, rfl, ⟨hM1, hT, hO, h328⟩, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, rfl, hbc.keep hA1⟩,
      ⟨hG, streamPlaced_of hsp h328 hpO hA1, ?_⟩, bcB_keep hbB hbc hA1 hnx (by omega)⟩, ⟨rfl, hTF⟩⟩
    rw [← hnM]
    omega

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s0C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s0C
