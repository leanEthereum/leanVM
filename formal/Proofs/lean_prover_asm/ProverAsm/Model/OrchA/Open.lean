module

public import ProverAsm.Model.Orch.UpTo
public import ProverAsm.Model.RingSwitch.Prove
public import ProverAsm.Model.Whir.Recursive.Equiv

/-!
# The stacked opening's contract, from the ring switch's and the WHIR prover's models

The orchestration's contract on `stack_open::open_batch_mixed_whir_stacked` (`Stages.openBatch`),
from lane A's models of its parts: the ring switch (`RingSwitch.ringSwitchProve`,
`ringSwitchProve_eq`) and the recursive WHIR prover (`Whir.Recursive.recursiveProver`,
`recursiveProver_openingLevels`).

The glue: `openBatchA` is the stacked opening as those parts compose, the ring switch on the
Keccak opening's point and slices, the batching challenge `c`, then the recursive prover on the
ladder of the stack, from the lanes' state `init c r` (what `stack_open::basis` and `whir_induce`
build from the claims, the ring switch's claim `r` and the stack). The models still missing are
hypotheses (`openBatch_of`): the opening is `openBatchA` (`OpenSpec`, the stacked opening's
model), the lanes' state holds the claims' weight table and the stack's table (`hinit`, the basis
and induce models), and the lanes' rounds are their tables' (`LanesSpec`, the WHIR lanes' model).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier ProverAsm.Model.Orch

@[expose] public section

variable {T : Types}

/-- **`open_batch_mixed_whir_stacked` as lane A's models compose**, at the stack's log-size `μ`
and the rate `ρ`: the ring switch on the Keccak opening `(point, slices)`, the batching challenge
`c`, then the recursive WHIR prover on the ladder, from the lanes' state `init c r`. -/
def openBatchA {σ : Type} (L : Whir.Recursive.LaneRounds σ) (init : E → RingOut → σ)
    (target : E → RingOut → E) (nLanes : Nat) (chunkOf : Nat → Nat) (μ ρ : Nat)
    (point slices : List E) : Script Unit :=
  (RingSwitch.ringSwitchProve point slices).bind fun r ↦ Script.sampleE.bind fun c ↦
    match Whir.ladder μ ρ with
    | none => .ret ()
    | some config =>
      Whir.Recursive.recursiveProver config μ L (init c r) (target c r) nLanes chunkOf

/-- **The stacked opening's model**: on point claims related to the descriptions `descs`
(`StackRel`) and the Keccak opening's 64 slices, `Callees.openBatch` is `openBatchA` from the
lanes' state `init points` (the stacked opening's model proves it). -/
def OpenSpec {σ : Type} (C : Callees T) (L : Whir.Recursive.LaneRounds σ)
    (init : List Orch.StackClaim → E → RingOut → σ) (target : E → RingOut → E) (nLanes : Nat)
    (chunkOf : Nat → Nat) (W : LeanVM.Prover.Witness) (ρ : Nat) (q : Array K) : Prop :=
  ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
    ∀ point slices, slices.length = 64 →
      C.openBatch W.layout.stackLog ρ q points
          ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
        openBatchA L (init points) target nLanes chunkOf W.layout.stackLog ρ point slices

/-- **The stacked opening** (`Stages.openBatch`, with the Keccak opening's 64 slices): the ring
switch then the WHIR opening of the claims and the stack, from the stacked opening's model
(`hopen`), the lanes' first tables (`hinit`: the weight table of the ring switch's claim and the
descriptions at the powers of `c`, and the stack's table) and the lanes' rounds (`hL`). -/
theorem openBatch_of {σ : Type} (C : Callees T) (L : Whir.Recursive.LaneRounds σ)
    (tab : σ → Array E × Array E) (hL : Whir.Recursive.LanesSpec L tab)
    (init : List Orch.StackClaim → E → RingOut → σ) (target : E → RingOut → E) (nLanes : Nat)
    (chunkOf : Nat → Nat) {W : LeanVM.Prover.Witness} {ρ : Nat} {q : Array K}
    (hopen : OpenSpec C L init target nLanes chunkOf W ρ q)
    (hinit : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
      ∀ c r, tab (init points c r) =
        (basisTableA W.layout.stackLog (powers c (descs.length + 1)) (r.claim W.layout :: descs),
          stackTableA W.layout.stackLog W.stack)) :
    ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
      ∀ point slices, slices.length = 64 →
        C.openBatch W.layout.stackLog ρ q points
            ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
          (ringFast point slices).bind fun r ↦
            openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs) := by
  intro points descs hrel point slices hs
  rw [hopen points descs hrel point slices hs, openBatchA, RingSwitch.ringSwitchProve_eq _ _ hs]
  refine congrArg (Script.bind _) (funext fun r ↦ ?_)
  unfold openingFast
  refine congrArg (Script.bind _) (funext fun c ↦ ?_)
  cases hcfg : Whir.ladder W.layout.stackLog ρ with
  | none => rfl
  | some config =>
    exact Whir.Recursive.recursiveProver_openingLevels W.layout.stackLog ρ config hcfg W.stack
      (powers c (descs.length + 1)) (r.claim W.layout :: descs) L tab hL _
      (hinit points descs hrel c r) _ nLanes chunkOf

end

end ProverAsm.Model.OrchA
