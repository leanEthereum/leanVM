/-
  LeanVM.Guest.Child.Honest

  The honest prover of a child: the compiled honest prover of a witness whose sizes are the
  execution's own, so that its stack is the execution's committed size.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.Rom
public import Statement.LeanVmGuest
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.WithHash

/-!
# The honest prover of a child

A child's witness is an honest witness whose stacked size is the execution's committed size
(`ChildFor`; the specification witness is one within the cap, `LeanVM.Prover.childFor_trace`).
`Rom.honestComp?` is `Rom.honestComp` with `none` where it
makes no proof; `ChildSpec` is a prover that is it at a child's witness or makes no proof.
-/

namespace LeanVM.Guest.Child

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.KeccakHash
open Air.Flat (EnsembleWitness)

@[expose] public section

/-- The witness of a child's proof: an honest witness of the execution whose stacked size is the
execution's committed size. -/
def ChildFor (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ : ℕ)
    (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)) (s : Sizes) : Prop :=
  HonestFor prog input t ρ w s ∧ (LeanIsa.blocks prog s).total = t.committedSize

/-- The specification's honest prover of a child at a witness: `Rom.honestComp?` at leanVM's
seed, program and the witness's strategy, or no proof. -/
abbrev ChildSpec (A : HonestProverWithHash) (prog : LeanIsaProgram) (input : PublicInput)
    (t : Execution prog) (ρ fuel : ℕ) : Prop :=
  A prog input t ρ fuel = pure none ∨ ∃ w s, ChildFor prog input t ρ w s ∧
    A prog input t ρ fuel = Rom.honestComp? (leanVmSeed (bytecodeWords prog) (publicInputDigest
        input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmProver prog s ρ (stackOf prog s w)) fuel

end
end LeanVM.Guest.Child
