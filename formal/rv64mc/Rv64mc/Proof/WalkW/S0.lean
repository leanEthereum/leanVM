/-
  Rv64mc.Proof.WalkW.S0

  `walk`'s functional part `S0` (template labels 14 to 22): `WalkT.s0` re-run with `Transcript::new`'s partial
  contract (`Spec.Transcript.New.spec`) beside its total one (`HoldsT.of_holds`), so that the transcript at `tr top`
  is the Model's `t0` (`F23`). The IV at the bytecode's `+ 32` and the public input are digests' bytes
  (`Model.exists_digestBits`), and `Transcript::new`'s `TState.new` of them is `t0` (`tState_new_eq`). As `WalkT.s0`,
  the part starts from `I14a` (`I14` with the memory at or above `top` as at the entry), so the entry's objects
  (`PreAl`'s bytecode, public input and proof) are read in the memory at the call through `Agree`.

  ## Main definitions

  * `NewPostW`

  ## Main results

  * `digestAt_keep`, `tState_new_eq`, `newSealedW`, `s0W`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.S0
import Rv64mc.Spec.Transcript.New

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Spec.Walk (ProofBodyAt BytecodeAt)
open Rv64mc.Spec.Walk.Execution (PreAl Pre)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A digest owned at `top` (`top` 8-byte aligned) is kept by an agreeing memory. -/
theorem digestAt_keep {top a : Word} {m M : MachineState} {d : List (BitVec 8)} (hA : Agree env top m M)
    (ho : env.Owned m top a Layouts.Digest.byteSize) (h8 : top.toNat % 8 = 0) (hd : DigestAt m a d) :
    DigestAt M a d := by
  obtain ⟨hl, hw, hb⟩ := hd
  simp only [Layouts.Digest.byteSize] at hl ho
  refine ⟨hl, hw, fun k hk => ?_⟩
  have hk32 : k < 32 := by rw [hl] at hk; exact hk
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by have := ho.2; omega)
  have hal := toNat_alignToDword (a + BitVec.ofNat 64 k)
  rw [e] at hal
  rw [getByte_congr (by
    rcases ho.1 with h | h
    · exact hA.below _ (by omega)
    · exact hA.above _ (by omega))]
  exact hb k hk

/-- The 32 bytes from `a + 32` of 64 owned at `top` are owned at `top`. -/
theorem owned_iv {top a : Word} {m : MachineState} (ho : env.Owned m top a Layouts.Bytecode.byteSize) :
    env.Owned m top (a + 32#64) Layouts.Digest.byteSize := by
  simp only [Layouts.Bytecode.byteSize, Layouts.Digest.byteSize] at ho ⊢
  unfold Env.Owned at ho ⊢
  have e : (a + 32#64).toNat = a.toNat + 32 := toNat_add_ofNat (by omega)
  rw [e]
  exact ⟨by rcases ho.1 with h | h <;> omega, by omega⟩

/-- **`Transcript::new` of digests of the IV's and the public input's bytes is `t0`.** -/
theorem tState_new_eq {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {iv d : Digest}
    (hiv : Model.digestBits iv = bc.fiatShamirIv) (hd : Model.digestBits d = pi) :
    Model.TState.new pf iv d true = t0 bc pi pf := by
  rw [Model.TState.new, t0, hiv, hd]

/-- `Transcript::new`'s total postcondition at `walk`'s call and the transcript at `tr top` the Model's `t`, sealed. -/
@[irreducible] def NewPostW (env : Env) (top : Word) (regs : Reg → Word) (t : Model.TState) (r : Reg → Word)
    (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  NewPost env top regs r M r' M' ∧ TranscriptAt env M' (tr top) t

/-- **`Transcript::new`'s total and partial contracts at `walk`'s call**, the proof and the two digests read in the
    memory `M1` it sees. -/
theorem newSealedW {p : Lprog (Op Reg) Reg} {j needN : Nat} (hnew : Transcript.TranscriptNewT.specT env p j needN)
    (hnewF : Spec.Transcript.New.spec env p j needN)
    {top : Word} {regs : Reg → Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hbc : BcT env M1 top (regs .x11)) (hpT : ProofT env M1 (regs .x13))
    (hpO : env.Owned M1 top (regs .x13) Layouts.Proof.byteSize)
    (wI : inWindow (regs .x12) Layouts.Digest.byteSize = true)
    (oI : OffStack env top (regs .x12) Layouts.Digest.byteSize)
    (hdO : env.Owned M1 top (regs .x12) Layouts.Digest.byteSize)
    {pf : Proof} {iv d : Digest} (hP : ProofAt env M1 (regs .x13) pf)
    (hiv : DigestAt M1 (regs .x11 + 32#64) (Model.digestBits iv)) (hd : DigestAt M1 (regs .x12) (Model.digestBits d)) :
    HoldsT env p j needN (NewPre top regs M1) (NewPostW env top regs (Model.TState.new pf iv d true))
      (Spec.Whir.SretOut Layouts.Transcript.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hboth := HoldsT.of_holds (newSealed hnew (regs := regs) (M1 := M1) hlim htop hal hbc hpT hpO wI oI)
    (hnewF pf iv d)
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
    unfold NewPostW
    unfold Spec.Transcript.New.Post at hP2
    rw [hcp.2.1] at hP2
    exact ⟨hP1, hP2⟩

/-- **`S0` with the transcript `t0`**: from `I14a`, `Transcript::new`, then `I23W`. -/
theorem s0W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need) (hnew : Transcript.TranscriptNewT.specT env p L.new.idx needN)
    (hnewF : Spec.Transcript.New.spec env p L.new.idx needN) : S0W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC hPA _hF houts R M hI
  have g23 : Goes env p i Q ret top rest regs m 46 (I23W bc pi pf) := houts (46, I23W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, h10, h11, h12, h13, hM⟩, hab⟩ := hI
  have hA := agree_entry hM hC (by omega) hab
  have hbc := hC.bc.keep hA
  have hpT := ProofT.keep hC.pT hC.pO hA
  have hpO := hA.owned_keep hC.pO
  have hpM := OpeningsT.keep hC.pM hC.pO hA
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
  have hnew' := newSealedW hnew hnewF (regs := regs) (M1 := M) hlim hW.top_le hal hbc hpT hpO hC.wI
    ((show OffStack env top (regs .x12) 32 from hC.oI)) (hA.owned_keep hOD) hPM hivM hdM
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
    unfold NewPostW NewPost at hpost
    obtain ⟨⟨hT, hO, h328⟩, hTF⟩ := hpost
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
    exact g23 _ _ ⟨⟨⟨rfl, rfl, ⟨hM1, hT, hO, h328⟩, OpeningsT.keep hpM hpO hA1⟩, rfl, rfl, hbc.keep hA1⟩,
      ⟨rfl, hTF⟩⟩

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s0W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s0W
