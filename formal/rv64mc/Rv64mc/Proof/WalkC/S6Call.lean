/-
  Rv64mc.Proof.WalkC.S6Call

  `verify_keccak`'s combined contract at `walk`'s call (label 540): `WalkB.vkSealedX` (no abort, the no-abort cut's
  facts) and the functional `VerifyKeccakW.FnT` at ghosts `t`, `inst`, `output`, combined by `HoldsT.and_both` and
  sealed. The functional precondition's safety half (`VerifyKeccakT.PreT`) and its slot arguments come from
  `VkPreX`'s; `walk` adds the values (`VkVal`). After the call, besides `VkPostX`: the frame words `FrF` reads kept,
  the memory agreeing with the one before on the heap and above `top`, and the Model's result at the shape `sh`: the
  openings at `slot` and the transcript at `tr top`, or the `Err` tag.

  ## Main definitions

  * `VkVal`, `VkPreC`, `VkRes`, `VkPostC`

  ## Main results

  * `vkSealedC`
-/

import Rv64mc.Proof.WalkC.S6Defs
import Rv64mc.Proof.WalkB.S6X
import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr VkPre)
open Rv64mc.Proof.WalkW (slot)
open Rv64mc.Proof.WalkB (VkPreX VkPostX VkPreB)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt shapeOf)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The values at the call**: the transcript `t` at `tr top`, `instance` (`a4`, `a5`) and `output` (`a6`, `25`
    elements) live with their values, the shape (`a2`, `a3`) `sh`. -/
def VkVal (top : Word) (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  TranscriptAt env M' (tr top) t ∧ SliceArgs EListAt M' (r .x14) (r .x15) (inst.map Model.limbs) ∧
    env.Live M' (r .x14) (Layouts.E.byteSize * inst.length) ∧ EListAt M' (r .x16) (output.map Model.limbs) ∧
    output.length = 25 ∧ env.Live M' (r .x16) (Layouts.E.byteSize * 25) ∧ shapeOf r = sh

/-- `verify_keccak`'s arguments at its call, sealed: `VkPreX` and `VkVal`. -/
@[irreducible] def VkPreC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  VkPreX env ret top regs m r M' ∧ VkVal (env := env) top sh t inst output r M'

/-- **The Model's result at the return**: the openings at `slot` and the transcript at `tr top`, or the `Err` tag. -/
def VkRes (env : Env) (top : Word) (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E)
    (m' : MachineState) : Prop :=
  match (Model.verifyKeccakRust sh inst output).run t with
  | some (o, t') => OpeningsAt env m' (slot top) o ∧ TranscriptAt env m' (tr top) t'
  | none => m'.getMem (slot top) = 18446744073709551615#64

/-- After `verify_keccak`, sealed: `VkPostX`, the frame words `FrW` kept, the memory agreeing on the heap and above
    `top`, `VkRes`. -/
@[irreducible] def VkPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) (r : Reg → Word) (M' : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  VkPostX env ret top regs m r M' r' m' ∧ (∀ b, FrW top b → m'.getMem b = M'.getMem b) ∧
    WalkT.Agree env top M' m' ∧ VkRes env top sh t inst output m'

/-- The words `verify_keccak` writes lie in `walk`'s frame apart from `FrW` below `top - 472`. -/
private theorem out_frw {t a : Nat} (ht : 1264 ≤ t)
    (h : (t - 560 ≤ a ∧ a < t - 560 + 88) ∨ (t - 1112 ≤ a ∧ a < t - 1112 + 328) ∨ a = t - 776) :
    t - 1264 ≤ a ∧ a < t - 472 ∧ ¬ ((t - 752 ≤ a ∧ a < t - 560) ∨ (t - 1200 ≤ a ∧ a < t - 1152)) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1264 := ⟨t - 1264, by omega⟩
  simp only [show u + 1264 - 560 = u + 704 by omega, show u + 1264 - 1112 = u + 152 by omega,
    show u + 1264 - 776 = u + 488 by omega, show u + 1264 - 1264 = u by omega, show u + 1264 - 472 = u + 792 by omega,
    show u + 1264 - 752 = u + 512 by omega, show u + 1264 - 1200 = u + 64 by omega,
    show u + 1264 - 1152 = u + 112 by omega] at h ⊢
  omega

/-- **`verify_keccak`'s combined contract at its call** (label 540), from `VkPreC` to `VkPostC`. -/
theorem vkSealedC {p : Lprog (Op Reg) Reg} {j needK : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hvk : HoldsT env p j needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hvkF : Keccak.VerifyKeccakW.FnT env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) :
    HoldsT env p j needK (VkPreC env ret top regs m sh t inst output) (VkPostC env ret top regs m sh t inst output)
      Keccak.VerifyKeccakT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have hP1 := hC.pO
  simp only [Layouts.Proof.byteSize] at hP1
  have hF : HoldsT env p j needK (VkPreC env ret top regs m sh t inst output)
      (Keccak.VerifyKeccakW.PostF env t inst output) Keccak.VerifyKeccakT.Out AbortStop := by
    refine Isa.TContract.mono (hvkF t inst output) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    unfold VkPreC at hcp
    obtain ⟨hX, hT, hs, hl1, hE, h25, hl2, -⟩ := hcp
    unfold VkPreX at hX
    obtain ⟨hv, -⟩ := hX
    unfold VkPreB at hv
    obtain ⟨hv, -, -, -, -, -, hd2, -⟩ := hv
    unfold VkPre at hv
    obtain ⟨e2, e10, e11, s1, s2, hB, -⟩ := hv
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    refine ⟨?_, ?_, ?_, hs, hl1, hE, h25, hl2, hd2⟩
    · unfold Keccak.VerifyKeccakT.PreT
      rw [e2, e10, e11]
      refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
        by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
                      rw [es, etr']; omega,
        by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
           rcases hP1.1 with h | h <;> omega, s1, s2⟩
    · rw [e11]; exact hT
    · unfold NextScalar.SlotArgs ProofSafe proofAddr InFrame Apart Env.Live
      rw [e2, e10, e11, hB.2.2.2]
      simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultKeccakOpenings.byteSize]
      rw [hsp, es, etr']
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
      · rcases hP1.1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · rcases hP1.1 with h | h <;> omega
  refine Isa.TContract.mono ((WalkB.vkSealedX (ret := ret) hvk hC hlim htop hal).and_both hF)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ⟨by unfold VkPreC at hcp; exact hcp.1, hcp⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hPX, hPF⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold VkPreC at hcp
  obtain ⟨hX, -, -, -, -, -, -, hsh⟩ := hcp
  unfold VkPreX at hX
  obtain ⟨hv, -⟩ := hX
  unfold VkPreB at hv
  obtain ⟨hv, -⟩ := hv
  unfold VkPre at hv
  obtain ⟨e2, e10, e11, -, -, hB, -⟩ := hv
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
    simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
  have hO' : ∀ a, Keccak.VerifyKeccakT.Out r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat < top.toNat - 472 ∧
      ¬ ((top.toNat - 752 ≤ a.toNat ∧ a.toNat < top.toNat - 560) ∨
        (top.toNat - 1200 ≤ a.toNat ∧ a.toNat < top.toNat - 1152)) := fun a h => by
    unfold Keccak.VerifyKeccakT.Out at h
    rw [e10, e11] at h
    refine out_frw (by omega) ?_
    rcases h with h | h | h
    · unfold InRange at h; rw [es] at h; exact .inl h
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; exact .inr (.inl h)
    · rw [h, e336]; exact .inr (.inr rfl)
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Keccak.VerifyKeccakT.Out r M' b → m'.getMem b = M'.getMem b :=
    fun b h1 h2 => hf.getMem_above (by omega) (by rw [hsp]; exact h1) h2
  have kt : ∀ b : Word, top.toNat - 472 ≤ b.toNat → m'.getMem b = M'.getMem b :=
    fun b hb => ka b ((Nat.sub_le_sub_left (by decide) _).trans hb) fun ho => by have := (hO' b ho).2.1; omega
  have hA : WalkT.Agree env top M' m' :=
    ⟨hf.1, fun b hb => hf.getMem_below_next hnM hb fun ho => by have := (hO' b ho).1; omega,
      fun b hb => kt b (by omega)⟩
  unfold VkPostC
  refine ⟨hPX, fun b hb => ?_, hA, ?_⟩
  · rcases hb with h | h | h
    · exact ka b (by omega) fun ho => (hO' b ho).2.2 (.inl h)
    · exact ka b (by omega) fun ho => (hO' b ho).2.2 (.inr h)
    · exact kt b (by omega)
  · have hPost := hPF.2
    unfold Spec.Keccak.VerifyKeccak.Post at hPost
    subst hsh
    unfold VkRes
    revert hPost
    generalize (Model.verifyKeccakRust (shapeOf r) inst output).run t = res
    rcases res with _ | ⟨o, t'⟩
    · intro h
      rw [e10] at h
      simp only [Layouts.ResultKeccakOpenings.tagOffset, BitVec.add_zero] at h
      exact h
    · intro h; rw [e10, e11] at h; exact h

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.vkSealedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.vkSealedC
