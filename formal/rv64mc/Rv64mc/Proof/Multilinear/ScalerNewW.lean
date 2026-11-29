/-
  Rv64mc.Proof.Multilinear.ScalerNewW

  `Scaler::new(r, uses)` (function 93) keeps its total contract with the partial postcondition
  (`ScalerNewT.specT`) over `Scaled::new`'s functional total contract (`Field.ScaledNewW.FnT`), so with no partial
  contract of either as a hypothesis: `ScalerNewT.total` combines `safe` with the partial proof, which rests on
  `Scaled::new`'s partial contract; `totalF` runs the nine instructions once, the tail call's postcondition giving
  both `PostS` and `NewPost` (its buffer fresh, so live at the return).

  ## Main results

  * `totalF`
-/

import Rv64mc.Proof.Multilinear.ScalerNewT
import Rv64mc.Proof.Field.ScaledNewW

namespace Rv64mc.Proof.Multilinear.ScalerNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Multilinear.ScalerNewT (NewPreT PostS specT)
open Rv64mc.Gen.Verifier.Multilinear.Scaler.New (Link tmpl)

/-- `NewPost`, sealed so that the executor keeps it as one goal. -/
@[irreducible] def NewPostS (env : Env) (r : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NewPost env r regs m r' m'

theorem newPostS {env : Env} {r : E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    NewPostS env r regs m r' m' ↔ NewPost env r regs m r' m' := by
  unfold NewPostS; rfl

set_option rv_sym.heap true in
/-- The steps, with `NewPost` sealed. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : needS ≤ need) (hsn : Field.ScaledNewW.FnT env p L.new.idx needS)
    (r : E) :
    HoldsT env p i need (NewPreT env r)
      (fun regs m r' m' => PostS env regs m r' m' ∧ NewPostS env r regs m r' m') NewOut (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hsn]
  -- `Plain(r)`
  · rw [newPostS]
    unfold NewPost
    simp only [Model.Scaler.new, ScalerNew.uses_le hc, ↓reduceIte, ScalerAt]
    refine ⟨?_, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (ScalerNew.ne16 _).symm, MachineState.getMem_setMem_ne (ScalerNew.ne8 _).symm,
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ScalerNew.ne8_16 _), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  -- the tail call
  · exact fun _ => ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22, hret1_23⟩
  · rw [newPostS]
    unfold NewPost
    simp only [Model.Scaler.new, ScalerNew.uses_gt hc, ↓reduceIte, ScalerAt]
    obtain ⟨ptr, cap, hv, hf⟩ := hret1_24
    refine ⟨ptr, cap, hv, ?_⟩
    have := hf.2; have := hv.len_le
    rw [show Model.scaledNewE r = Model.scaledNew ((Model.limbs r).1, (Model.limbs r).2) from rfl]
    unfold Env.Live; simp only [Layouts.E.byteSize] at *; omega

/-- **`Scaler::new` keeps its total contract with the partial postcondition**, over `Scaled::new`'s functional total
    contract. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : needS ≤ need) (hsn : Field.ScaledNewW.FnT env p L.new.idx needS) :
    specT env p i need := fun r =>
  Isa.TContract.mono (total_raw env p i L hp hL hnS hsn r) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, hs, hn⟩, h5⟩ => ⟨⟨h1, h2, h3, hs, newPostS.mp hn⟩, h5⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Multilinear.ScalerNewW

/-- info: 'Rv64mc.Proof.Multilinear.ScalerNewW.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ScalerNewW.totalF
