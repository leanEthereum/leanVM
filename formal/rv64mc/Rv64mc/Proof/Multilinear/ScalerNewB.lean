/-
  Rv64mc.Proof.Multilinear.ScalerNewB

  `Scaler::new` never aborts on a heap holding `Scaled::new`'s budget (`safeB`): `ScalerNewT.safeT` with no stopping
  set, under `PreB`, `ScalerNewT.PreS` and `Fits env ScaledNewB.scaledBudget`. It stores `Plain` (no allocation) or
  tail-calls `Scaled::new` with the same slot and heap (`ScaledNewB.specB`). The proof is `ScalerNewT.safe`'s.

  ## Main definitions

  * `PreB`, `safeB`

  ## Main results

  * `safe`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.ScalerNewT
import Rv64mc.Proof.Field.ScaledNewB

namespace Rv64mc.Proof.Multilinear.ScalerNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Multilinear.ScalerNewT (PreS PostS)
open Rv64mc.Proof.Field.ScaledNewB (scaledBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Multilinear.Scaler.New (Link tmpl)

/-- The safety precondition with no abort: `PreS` and `Fits` of `Scaled::new`'s budget. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreS env regs m ∧ Fits env (fun _ _ => scaledBudget) regs m

/-- **`Scaler::new`'s safety contract with no abort**: `PreB` to `PostS`, writing at most the slot. -/
def safeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostS env) NewOut

set_option rv_sym.heap true in
/-- **`Scaler::new` never aborts**: the stores of `Plain`, or the tail call. -/
theorem safe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : needS ≤ need) (hsn : Field.ScaledNewB.specB env p L.new.idx needS) :
    safeB env p i need := by
  rv_autoT hp with [hL] using [hsn]
  exact fun _ => ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22, hret1_23⟩

/-- `PreB` at the heap end `NEXT + scaledBudget`: the slot is the caller's, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + scaledBudget = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho⟩, hf⟩, -⟩, -⟩ := h
  have hpl : Placed env m (regs .x10) 24 := OwnSliceB.placed_of_owned ho (by rw [ht]; omega)
  change (env.next m).toNat + scaledBudget ≤ env.heapEnd.toNat at hf
  refine ⟨⟨Runtime.WinB.InWin.lower hw hpl hn (by omega), ha, ho⟩, ?_⟩
  show (env.next m).toNat + scaledBudget ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Multilinear.ScalerNewB

/-- info: 'Rv64mc.Proof.Multilinear.ScalerNewB.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ScalerNewB.safe
