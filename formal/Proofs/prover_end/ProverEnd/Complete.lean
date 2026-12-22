module

public import Security.LeanVmCompleteness
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Protocol.EndToEnd.Complete.Rpm

/-!
# The model's bytes are complete

`LeanVM.Completeness` (`Security/LeanVmCompleteness.lean`, proved by `lean_vm` as
`completeness_of_vcv completeness_holds_vcv`) bounds the probability that the honest prover's proof
of a valid choice is rejected, over a random permutation `π`. The pinned prover does not run
`LeanVM.Prover.prove`: it runs the model's transcript (`ProverAsm.Model.Orch.prove`'s script) from
the sponge's seed, over Keccak-f[1600]. This module joins the two:

* `ModelComputesProve S`: on every valid choice, over every permutation in every monad,
  `LeanVM.Prover.prove` is the run of the script `S c` from the seed (the model's: the second
  conclusion of `modelProve_eq_specProve_all`, `ProverAsm/Model/End/Combined.lean`, which is stated
  for every monad and permutation);
* `modelCompleteness`: the completeness experiment with the model's script in place of the
  statement's prover has the same bound;
* `MachineRefines bytes S`: the machine's bytes on a valid choice are the run of `S c` over
  Keccak-f[1600] in `Id` (what `ProveCorrect`'s `OK` status gives through the shim's `ProveSpec`, on
  the machine-code side), and `machineBytes_eq_proof`: they are then the statement's proof, the
  one `Input.proof` names.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- The run of the script `S` beside `verify_execution` from the sponge's seed, over the
permutation `F`. -/
def runModel {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (prog : LeanIsaProgram)
    (input : PublicInput) (S : Script Unit) : m (Option Proof) :=
  spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
    runScript F (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
      S s

/-- **The model's script computes the statement's prover** on every valid choice, over every
permutation in every monad (owner: the model's end theorem, `modelProve_eq_specProve_all`'s second
conclusion on the model's transcript, with its own hypotheses). -/
def ModelComputesProve (S : CompletenessChoice → Script Unit) : Prop :=
  ∀ c : CompletenessChoice, c.Valid → ∀ {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState),
    Prover.prove F c.program c.input c.execution c.ρ = runModel F c.program c.input (S c)

open Classical in
/-- The model's prover: the run of its script on a valid choice, the statement's prover elsewhere
(where the event the bound counts is false). -/
noncomputable def modelProver {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    (S : CompletenessChoice → Script Unit) (c : CompletenessChoice) : m (Option Proof) :=
  if c.Valid then runModel F c.program c.input (S c)
  else Prover.prove F c.program c.input c.execution c.ρ

/-- The completeness experiment with the model's prover in place of the statement's. -/
noncomputable def modelExperiment (S : CompletenessChoice → Script Unit)
    (adversary : CompletenessAdversary) : Rpm.Comp (CompletenessChoice × Bool) := do
  let choice ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation choice.program choice.input
    (modelProver Rpm.queryPermutation S choice)
  return (choice, accepted)

/-- **The model's bytes are complete**: where the model's script computes the statement's prover,
an adversary of at most `Q` queries to `π` and `π⁻¹` makes the model's proof of a valid choice
rejected, or none made, with probability at most `completenessBound Q`. -/
theorem modelCompleteness {S : CompletenessChoice → Script Unit} (hS : ModelComputesProve S)
    (adversary : CompletenessAdversary) (Q : Nat)
    (hQ : adversary.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (modelExperiment S adversary)) (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q := by
  have e : modelExperiment S adversary = completenessExperiment adversary := by
    unfold modelExperiment completenessExperiment
    congr 1
    funext c
    unfold modelProver
    split_ifs with hc
    · rw [hS c hc]
    · rfl
  rw [e]
  exact completeness_of_vcv completeness_holds_vcv adversary Q hQ

/-- **The machine runs the model's script** on every valid choice (owner: the machine-code side,
`ProveCorrect`'s `OK` status through the shim's `ProveSpec`): its bytes are the run of `S c` over
Keccak-f[1600] in `Id`. -/
def MachineRefines (bytes : CompletenessChoice → Option Proof) (S : CompletenessChoice → Script Unit) :
    Prop :=
  ∀ c : CompletenessChoice, c.Valid → bytes c = Id.run (runModel (m := Id) keccakF1600 c.program c.input (S c))

/-- **The machine's bytes are the statement's proof** on a valid choice: `LeanVM.Prover.prove` over
Keccak-f[1600] in `Id`, the proof whose completeness `modelCompleteness` bounds over a random
permutation. -/
theorem machineBytes_eq_proof {S : CompletenessChoice → Script Unit} (hS : ModelComputesProve S)
    {bytes : CompletenessChoice → Option Proof} (hM : MachineRefines bytes S) (c : CompletenessChoice)
    (hc : c.Valid) :
    bytes c = Id.run (Prover.prove (m := Id) keccakF1600 c.program c.input c.execution c.ρ) := by
  rw [hM c hc, hS c hc]

end

end ProverEnd
