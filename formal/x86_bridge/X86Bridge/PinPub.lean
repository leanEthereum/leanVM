module

public import X86Bridge.PinProve

/-!
# P10: the public input's challenge `r_pi`

`prove_scalars` samples `r_pi` (`Mv.sampleE`) and sends nothing; `formal/`'s `publicInputPhase` samples its challenge
and returns the two memory columns' claims at `(challenge, 0, ..., 0)` (`pubClaims`). `piRel`, the relation P12 and
P13 read: both sides' claims are `pubClaims` at `vE r_pi`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Prover
open X86.Pilot.NodeAggModel (Guest)
open X86.Model.LeanVmCore.Prover (Deps)
open X86Bridge.BatchAD (vE)

/-- `publicInputPhase`'s claims at the challenge `c`. -/
def pubClaims (layout : Verifier.Layout) (pd : Digest) (c : E) : List ColumnClaim :=
  let halves := digestHalves pd
  let publicLimbs := ([0, 1] : List (Fin 2)).map fun limb ↦
    multilinearEval [ofK (halves.1.limb limb), ofK (halves.2.limb limb)] [c]
  let publicPoint := c :: List.replicate ((layout.placement memory0).variableCount - 1) 0
  List.zipWith (fun column value ↦ ⟨column, publicPoint, value⟩) [memory0, memory1] publicLimbs

theorem publicInputPhase_eq (layout : Verifier.Layout) (pd : Digest) :
    publicInputPhase layout pd = .sample fun c => .ret (pubClaims layout pd c) := rfl

/-- **P10's relation**: the verifier's and the script's claims are `pubClaims` at `r_pi`'s value. -/
def piRel {D : Deps} {G : Guest} (E : Env D G) (rpi : X86.Model.V) (pub' pub : List ColumnClaim) : Prop :=
  pub' = pubClaims E.W.layout E.pd (vE rpi) ∧ pub = pub'

/-- **P10** (`ProvePhases.pub` at `piR := piRel`). -/
theorem pub_match {D : Deps} {G : Guest} (E : Env D G) :
    Match (fun rpi pub' pub nt => piRel E rpi pub' pub ∧ nt = E.trees0) E.trees0 false
      X86.Pilot.StackOpenModel.Mv.sampleE (publicInputPhase E.W.layout E.pd)
      (Script.alongside (publicInputPhase E.W.layout E.pd) Script.sampleE) := by
  rw [publicInputPhase_eq]
  exact Match.sample fun _ => Match.ret ⟨⟨rfl, rfl⟩, rfl⟩

end X86Bridge.Pin

end
