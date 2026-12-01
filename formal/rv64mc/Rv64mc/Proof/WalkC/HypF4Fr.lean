/-
  Rv64mc.Proof.WalkC.HypF4Fr

  `HypF4` from track P13b's second contract of `verify_keccak`, `VerifyKeccakFr.FnFr` (`hypF4_of_fnFr`). `FnFr` states
  each openings' vector of capacity `0` or fresh over its capacity; `HypF4` asks it of length `0` or fresh over its
  length, which follows as the length is at most the capacity (`OpeningsAt`, in `FnFr`'s functional postcondition).

  ## Main results

  * `freshOr_of_freshAt`, `vkFresh_of`, `hypF4_of_fnFr`
-/

import Rv64mc.Proof.WalkC.HypF4
import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime

variable {env : Env}

/-- A vector of capacity `0` or fresh over its capacity is of length `0` or fresh over its length. -/
theorem freshOr_of_freshAt {m m' : MachineState} {a : Word} {xs : List (Word × Word)}
    (h : Keccak.VerifyKeccakFr.FreshAt env m m' a) (hv : LiveVecAt env Layouts.E.byteSize EListAt m' a xs) :
    FreshOr env m m' a xs.length := by
  obtain ⟨ptr, cap, hV, -⟩ := hv
  have hle := hV.len_le
  have hlt := hV.cap_lt
  unfold Keccak.VerifyKeccakFr.FreshAt Keccak.VerifyKeccakFr.FrV at h
  rw [hV.cap_eq] at h
  rcases h with h0 | ⟨h1, h2⟩
  · left
    have e := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at e
    omega
  · right
    have ec : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
    rw [ec] at h2
    refine ⟨h1, ?_⟩
    simp only [Layouts.E.byteSize] at h2 ⊢
    omega

/-- `FnFr`'s postcondition gives F4's conjunct. -/
theorem vkFresh_of {t : Model.TState} {inst output : List E} {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} (h : Keccak.VerifyKeccakFr.PostFr env t inst output regs m r' m') :
    VkFresh env t inst output regs m r' m' := by
  obtain ⟨⟨-, hP⟩, hF⟩ := h
  unfold Spec.Keccak.VerifyKeccak.Post at hP
  unfold Keccak.VerifyKeccakFr.FreshPost at hF
  unfold VkFresh
  split
  · rename_i o t' heq
    rw [heq] at hP
    rw [show Keccak.VerifyKeccakW.shOf regs = Spec.Keccak.VerifyKeccak.shapeOf regs from rfl, heq] at hF
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := hP
    obtain ⟨f1, f2, f3⟩ := hF
    refine ⟨by simpa using freshOr_of_freshAt f1 o1, by simpa using freshOr_of_freshAt f2 o2, ?_⟩
    revert o3 f3
    cases o.outputs with
    | none => intros; trivial
    | some pw => intro o3 f3; simpa using freshOr_of_freshAt (f3 pw rfl) o3.1
  · trivial

/-- **`HypF4` from track P13b's `FnFr`.** -/
theorem hypF4_of_fnFr {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Keccak.VerifyKeccakFr.FnFr env p i need) :
    HypF4 env p i need :=
  fun t inst output => Isa.TContract.mono (h t inst output) (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, hP.1, vkFresh_of hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.hypF4_of_fnFr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.hypF4_of_fnFr
