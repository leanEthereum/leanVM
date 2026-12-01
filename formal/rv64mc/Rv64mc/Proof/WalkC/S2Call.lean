/-
  Rv64mc.Proof.WalkC.S2Call

  The calls of `walk`'s combined part `S2` (template labels 85 to 128) by one contract each, no-abort and functional
  at once, sealed: `next_scalars(2)` at step 101 (`nsSealedC2`: `WalkB.nsSealedB2` beside the partial
  `Spec.Transcript.NextScalars.spec`), `Digest::from_halves` at step 116 (`fhSealedC`: its no-abort contract, already
  functional, with its digest kept), `read_ood` at step 121 (`roSealedC`: `WalkB.roSealedB` beside the partial
  `readOodSpec`, at the `stack_log` word of the moved `Layout`). Also the cuts inside `S2C`: `J1C`, `J2C`.

  ## Main definitions

  * `NsPostC2`, `FhPostC`, `RoPostC`, `J1C`, `J2C`

  ## Main results

  * `nsSealedC2`, `fhSealedC`, `roSealedC`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.S2B
import Rv64mc.Proof.WalkB.S2Y

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT (TranscriptAtT OwnedT)
open Rv64mc.Proof.WalkT (sp tr NsPre RoPre FhPre)
open Rv64mc.Proof.WalkW (InvW FJ1 FJ2)
open Rv64mc.Proof.WalkB (JY k45 NsWE2 FhWB RoWB NsPreB2 NsPostB2 RoPreB RoPostB nsSealedB2 roSealedB)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `next_scalars(2)` at step 101 -/

/-- `NsPostB2` and `next_scalars(2)`'s partial postcondition `Ns2F`, sealed. -/
@[irreducible] def NsPostC2 (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  NsPostB2 env top M1 r M r' M' ∧ WalkW.S2P.Ns2F env top M1 t M'

/-- **`next_scalars`' no-abort and partial contracts at step 101.** -/
theorem nsSealedC2 {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : NsWE2 env p j needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p j needN) {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    (hg : Ground M1 (tr top) false) (hsp : StreamPlaced env M1 (tr top))
    (hfit : (env.next M1).toNat + 565 ≤ env.heapEnd.toNat) {t : Model.TState} (hTF : TranscriptAt env M1 (tr top) t) :
    HoldsT env p j needN (NsPreB2 top M1) (NsPostC2 env top M1 t) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (nsSealedB2 hns hlim htop hal hT hO hpO hg hsp hfit) (hnsF t)
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨hcp, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB2 at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold Spec.Transcript.NextScalars.Pre NextScalar.SlotArgs ProofSafe proofAddr
    rw [e10, e11, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize,
      Layouts.Transcript.proof] at hpO ⊢
    unfold InFrame Apart Env.Live
    rw [esp, etr, es]
    refine ⟨hTF, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB2 at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold NsPostC2
    refine ⟨hP1, ?_⟩
    unfold Spec.Transcript.NextScalars.Post at hP2
    have h2 : (r .x12).toNat = 2 := by rw [e12]; rfl
    unfold WalkW.S2P.Ns2F
    rw [h2, e10, e11] at hP2
    cases hr : (Model.TM.nextScalars 2).run t with
    | none =>
      rw [hr] at hP2
      rw [show Layouts.ResultVecE.tagOffset = 0 from rfl, BitVec.add_zero] at hP2
      exact hP2
    | some q =>
      rw [hr] at hP2
      exact hP2

/-! ## `Digest::from_halves` at step 116 -/

/-- After `from_halves`: its digest, `NEXT` kept, sealed. -/
@[irreducible] def FhPostC (env : Env) (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) :
    Prop :=
  Spec.Hash.DigestFromHalves.Post r M r' M' ∧ (env.next M').toNat ≤ (env.next M).toNat

/-- **`from_halves`' no-abort contract at step 116, with its digest.** -/
theorem fhSealedC {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfh : FhWB env p j needF)
    {top : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FhPre top) (FhPostC env) Spec.Hash.DigestFromHalves.Out := by
  have hlay := env.layout
  have e : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  refine Isa.TContract.mono hfh (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, by unfold FhPostC; exact ⟨hP.1, by have := hP.2; omega⟩⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold FhPre at hcp
  obtain ⟨e2', e10⟩ := hcp
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  unfold Hash.DigestFromHalvesT.PreT Spec.Hash.DigestFromHalves.Pre Env.Owned
  rw [e10, e2', toNat_alignToDword, e, esp]
  simp only [Layouts.Digest.byteSize]
  exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-! ## `read_ood` at step 121 -/

/-- `RoPostB` and `read_ood`'s partial postcondition `RoF2` at `stack_log` `s`, sealed. -/
@[irreducible] def RoPostC (env : Env) (top : Word) (M1 : MachineState) (t : Model.TState) (s : Nat)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  RoPostB env top M1 r M r' M' ∧ WalkW.S2P.RoF2 env top M1 t s M'

/-- **`read_ood`'s no-abort and partial contracts at step 121**, the `stack_log` word of `M1` the number `s`. -/
theorem roSealedC {p : Lprog (Op Reg) Reg} {j needR : Nat} (hro : RoWB env p j needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p j needR) {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    (hg : Ground M1 (tr top) false) (hsp : StreamPlaced env M1 (tr top))
    (h16 : 16 ≤ (M1.getMem (top + 18446744073709551032#64)).toNat)
    (h30 : (M1.getMem (top + 18446744073709551032#64)).toNat ≤ 30)
    (hfit : (env.next M1).toNat + 2080 ≤ env.heapEnd.toNat) {t : Model.TState} (hTF : TranscriptAt env M1 (tr top) t)
    {s : Nat} (hs : s < 2 ^ 64) (hsw : M1.getMem (top + 18446744073709551032#64) = BitVec.ofNat 64 s) :
    HoldsT env p j needR (RoPreB top M1) (RoPostC env top M1 t s)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (roSealedB hro hlim htop hal hT hO hpO hg hsp h16 h30 hfit) (hroF t)
  refine Isa.TContract.mono hboth (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ⟨hcp, ?_⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RoPreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold Spec.Whir.Transcript.TPre NextScalar.SlotArgs ProofSafe proofAddr
    rw [e10, e11, e2]
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultVecEE.byteSize,
      Layouts.Transcript.proof] at hpO ⊢
    unfold InFrame Apart Env.Live
    rw [esp, etr, es]
    refine ⟨hTF, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
    · rcases hpO.1 with h | h <;> omega
    · rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold RoPreB at hcp
    obtain ⟨hcp, e12⟩ := hcp
    unfold RoPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    unfold RoPostC
    refine ⟨hP1, ?_⟩
    unfold Spec.Whir.Transcript.OodPost at hP2
    have h2 : (r .x12).toNat = s := by rw [e12, hsw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    unfold WalkW.S2P.RoF2
    rw [h2, e10, e11] at hP2
    cases hr : (Model.readOodRust s 15).run t with
    | none =>
      rw [hr] at hP2
      simp only [Spec.Whir.Transcript.OodResultAt, Layouts.ResultVecEE.tagOffset, BitVec.add_zero] at hP2
      exact hP2
    | some q =>
      obtain ⟨⟨z, v⟩, t'⟩ := q
      rw [hr] at hP2
      simp only [Spec.Whir.Transcript.OodResultAt, EAt, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Ok.f0,
        Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
        Nat.reduceAdd, BitVec.reduceAdd] at hP2
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hP2
      exact ⟨h1, h2, h3, h4, h5⟩

/-! ## The cuts inside `S2C` -/

/-- Step 97 (pc 194): `JY k45` with `FJ1`. -/
def J1C : InvW := fun bc pi pf env ret top regs m R M => JY k45 env ret top regs m R M ∧ FJ1 env bc pi pf top R M

/-- Step 117 (pc 234): `JY (k45 + 565)` with `FJ2`. -/
def J2C : InvW := fun bc pi pf env ret top regs m R M =>
  JY (k45 + 565) env ret top regs m R M ∧ FJ2 env bc pi pf top R M

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.roSealedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.roSealedC
