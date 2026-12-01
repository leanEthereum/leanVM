/-
  Rv64mc.Proof.WalkW.S3Call

  What `walk`'s functional part `S3` (template labels 138 to 251) needs of the Model and of its calls. The Model's
  `kTab` at a layout of `build_layout`'s tables (`kTab_run`): `n_constraints` sums to `2`, so the grind has `0` bits
  and passes with the transcript unchanged, `xi` is the sponge's sample and its powers are five (`nPw`). The calls'
  functional contracts at their sites, sealed beside the total ones `WalkT.S3Keep` uses: `n_constraints` with its
  value (`ncW`), `grinding_bits` with its value (`gbW`), `grind_check` at `0` bits (`gcW`: `Ok`, the transcript
  kept), `Sponge::sample` (`saW`: the challenge's limbs, the sponge sampled), `powers` (`pwW`: the powers' fresh
  vector at `sp + 0x3b0`).

  ## Main definitions

  * `nCs`, `NcQ`, `GbQ`, `GcPreW`, `GcPostW`, `SaPreW`, `SaPostW`, `PwPreW`, `PwPostW`

  ## Main results

  * `tablesRust_nc`, `tablesRust_opcode`, `nCs_succ`, `kTab_run`, `ncW`, `gbW`, `gcW`, `saW`, `pwW`
-/

import Rv64mc.Proof.WalkW.S3Bus
import Rv64mc.Spec.Transcript.GrindCheck
import Rv64mc.Spec.Transcript.Sample
import Rv64mc.Spec.Transcript.GrindingBits
import Rv64mc.Spec.Field.Powers

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Runtime.VecReprT (VecT)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The Model's side -/

/-- The constraints of the first `j` tables. -/
def nCs (j : Nat) : Nat := (Model.nConstraintsRust.take j).sum

theorem tablesRust_nc : (Model.tablesRust.map Model.TableRust.nConstraints).sum = 2 := by decide

theorem tablesRust_length : Model.tablesRust.length = 6 := rfl

theorem tablesRust_opcode : ∀ k (hk : k < 6), (Model.tablesRust[k]'(by rw [tablesRust_length]; exact hk)).opcode = k :=
  by decide

theorem nCs_succ : ∀ j < 6, BitVec.ofNat 64 (Model.nConstraintsRust.getD j 0) + BitVec.ofNat 64 (nCs j) =
    BitVec.ofNat 64 (nCs (j + 1)) := by decide

theorem nCs_six : nCs 6 = 2 := rfl

/-- **`kTab` at `build_layout`'s tables**: the grind of `0` bits, `xi` the sponge's sample, its five powers. -/
theorem kTab_run {pi : List (BitVec 8)} {l : Model.LayoutRust} {rows : List (BitVec 64)} {rate : BitVec 64}
    {root : List (BitVec 8)} {z : List E} {v : E} {bus : Model.BusResultRust} (ht : l.tables = Model.tablesRust)
    (t : Model.TState) :
    (kTab pi l rows rate root z v bus).run t =
      (kDot pi l rows rate root z v bus ((Model.powersM (Model.limbs t.sponge.sample.1) 5).map Model.ofLimbsW)).run
        { t with sponge := t.sponge.sample.2 } := by
  unfold kTab
  rw [ht, tablesRust_nc]
  rfl

/-- `kTab_run` as a `RunEq`. -/
theorem RunEq.kTab {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {l : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {z : List E} {v : E}
    {bus : Model.BusResultRust} (ht : l.tables = Model.tablesRust) {t : Model.TState}
    (h : RunEq bc pi pf (kTab pi l rows rate root z v bus) t) :
    RunEq bc pi pf (kDot pi l rows rate root z v bus
      ((Model.powersM (Model.limbs t.sponge.sample.1) 5).map Model.ofLimbsW))
      { t with sponge := t.sponge.sample.2 } := by
  unfold RunEq at h ⊢
  rw [h, kTab_run ht]

/-! ## `n_constraints` and `grinding_bits` -/

/-- `n_constraints`' value, sealed. -/
@[irreducible] def NcQ (r : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = BitVec.ofNat 64 (Model.nConstraintsRust.getD (r .x10).toNat 0)

theorem ncQ {r : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} (h : NcQ r m r' m') :
    r' .x10 = BitVec.ofNat 64 (Model.nConstraintsRust.getD (r .x10).toNat 0) := by
  unfold NcQ at h; exact h

/-- **`n_constraints`' contract at `walk`'s calls**, with its value. -/
theorem ncW {p : Lprog (Op Reg) Reg} {j needK : Nat} (hnc : Layout.TableT.nConstraintsSpecT env p j needK) :
    HoldsT env p j needK (fun _ _ => True) NcQ (Stop := AbortStop) :=
  Isa.TContract.mono hnc (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, by unfold NcQ; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-- `grinding_bits`' value, sealed. -/
@[irreducible] def GbQ (r : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (r .x11 ++ r .x10))

theorem gbQ {r : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} (h : GbQ r m r' m') :
    r' .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (r .x11 ++ r .x10)) := by
  unfold GbQ at h; exact h

/-- **`grinding_bits`' contract at `walk`'s call**, with its value. -/
theorem gbW {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgb : Transcript.GrindingBitsT.specT env p j needG) :
    HoldsT env p j needG (fun _ _ => True) GbQ (Stop := AbortStop) :=
  Isa.TContract.mono hgb (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, by unfold GbQ; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h.elim)

/-- `grinding_bits` of `5 - 1` is `0`. -/
theorem gb_four : Model.grindingBitsRust (0#64 ++ 4#64) = 0 := by decide

/-! ## `grind_check` at `0` bits -/

/-- `grind_check`'s arguments at step 186, sealed: `GcPre`, the transcript `t` at `tr`, `0` bits. -/
@[irreducible] def GcPreW (env : Env) (top : Word) (t : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env top r M' ∧ TranscriptAt env M' (tr top) t ∧ r .x11 = 0#64

/-- `grind_check`'s postcondition at step 186, sealed: `GcPost`, `Ok`, the transcript still `t`. -/
@[irreducible] def GcPostW (env : Env) (top : Word) (t : Model.TState) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  GcPost env top r M r' M' ∧ r' .x10 = 18446744073709551615#64 ∧ TranscriptAt env M' (tr top) t

/-- **`grind_check`'s total and partial contracts at step 186**, at `0` bits. -/
theorem gcW {p : Lprog (Op Reg) Reg} {j needC : Nat} (hgc : Transcript.GrindCheckT.specT env p j needC)
    (hgcF : GrindCheck.spec env p j needC) {top : Word} (hlim : 1264 ≤ top.toNat) (t : Model.TState) :
    HoldsT env p j needC (GcPreW env top t) (GcPostW env top t) GrindCheck.Out (Stop := AbortStop) := by
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono (HoldsT.of_holds (gcSealed hgc (top := top)) (hgcF t))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreW at hcp
    obtain ⟨hg, hT, e11⟩ := hcp
    refine ⟨hg, ?_⟩
    have hg' := hg
    unfold GcPre at hg'
    obtain ⟨e2, e10, -, hO⟩ := hg'
    unfold GrindCheck.Pre InFrame ProofSafe proofAddr Env.Live
    rw [e10, e2, e11, esp, etr]
    have hq := hO.2
    simp only [Layouts.Transcript.byteSize, Layouts.Transcript.proof, Layouts.Proof.byteSize] at hq ⊢
    refine ⟨hT, ⟨by omega, by omega⟩, ?_, by decide⟩
    rcases hq.1 with h | h
    · exact .inl h
    · exact .inr (by rw [esp] at h; exact h)
  · have hcp := hpre.1.2.2.2.2.1
    unfold GcPreW at hcp
    obtain ⟨hg, -, e11⟩ := hcp
    unfold GcPre at hg
    obtain ⟨-, e10, -, -⟩ := hg
    unfold GrindCheck.Post at hP2
    rw [e11, e10] at hP2
    unfold GcPostW
    exact ⟨hP1, hP2⟩

/-! ## `Sponge::sample` -/

/-- `Sponge::sample`'s arguments at step 243, sealed: `SaPre`, the sponge at `tr` `s`. -/
@[irreducible] def SaPreW (env : Env) (top : Word) (s : Model.SpongeRust) (r : Reg → Word) (M' : MachineState) :
    Prop :=
  SaPre env top r M' ∧ SpongeAt M' (tr top + BitVec.ofNat 64 0) s

/-- `Sponge::sample`'s postcondition at step 243, sealed: `SaPost`, the challenge's limbs, the sponge sampled. -/
@[irreducible] def SaPostW (env : Env) (top : Word) (s : Model.SpongeRust) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  SaPost env top r M r' M' ∧ r' .x10 = (Model.limbs s.sample.1).1 ∧ r' .x11 = (Model.limbs s.sample.1).2 ∧
    SpongeAt M' (tr top + BitVec.ofNat 64 0) s.sample.2

/-- **`Sponge::sample`'s total and partial contracts at step 243.** -/
theorem saW {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hsaF : Sample.spec env p j needS) {top : Word} (hlim : 1264 ≤ top.toNat) (s : Model.SpongeRust) :
    HoldsT env p j needS (SaPreW env top s) (SaPostW env top s) Sample.Out (Stop := AbortStop) := by
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono (HoldsT.of_holds (saSealed hsa (top := top)) (hsaF s))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreW at hcp
    obtain ⟨hg, hS⟩ := hcp
    refine ⟨hg, ?_⟩
    have hg' := hg
    unfold SaPre at hg'
    obtain ⟨e2, e10, -, -⟩ := hg'
    unfold Sample.Pre InFrame
    rw [e10, e2, esp, etr]
    simp only [BitVec.add_zero] at hS
    simp only [Layouts.Sponge.byteSize]
    exact ⟨hS, by omega, by omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPreW at hcp
    obtain ⟨hg, -⟩ := hcp
    unfold SaPre at hg
    obtain ⟨-, e10, -, -⟩ := hg
    unfold Sample.Post at hP2
    rw [e10] at hP2
    unfold SaPostW
    simp only [BitVec.add_zero]
    exact ⟨hP1, hP2⟩

/-! ## `powers` -/

/-- `powers`' arguments at step 251, sealed: `PwPre`, the count `5`. -/
@[irreducible] def PwPreW (top : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  PwPre top r M' ∧ r .x13 = 5#64

/-- `powers`' postcondition at step 251, sealed: `PwPost`, the five powers of `(a1, a2)` fresh at `sp + 0x3b0`. -/
@[irreducible] def PwPostW (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  PwPost env top r M r' M' ∧ Spec.Multilinear.FreshVecE env M M' (top + 18446744073709551296#64)
    ((Model.powersM (r .x11, r .x12) 5).map Model.ofLimbsW)

/-- **`powers`' contract at step 251, with its powers.** -/
theorem pwW {p : Lprog (Op Reg) Reg} {j needW : Nat} (hpw : Field.PowersT.SpecT env p j needW) {top : Word}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needW (PwPreW top) (PwPostW env top) (Spec.Whir.SretOut Layouts.Vec.byteSize) AbortStop := by
  have e : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hpw (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold PwPreW PwPre at hcp
    obtain ⟨⟨e2, e10⟩, -⟩ := hcp
    unfold Field.PowersT.PreT Spec.Field.Powers.Pre Env.Owned
    rw [e10, e2, e, esp]
    simp only [Layouts.Vec.byteSize]
    exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold PwPreW PwPre at hcp
    obtain ⟨⟨-, e10⟩, e13⟩ := hcp
    obtain ⟨hF, hV, hL, -⟩ := hP
    unfold Spec.Field.Powers.Post at hF
    unfold PwPostW PwPost
    rw [e10] at hV hL hF
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hL
    simp only [BitVec.reduceAdd] at hL
    rw [e13] at hF
    exact ⟨⟨hV, hL⟩, hF⟩

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.kTab_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.kTab_run
