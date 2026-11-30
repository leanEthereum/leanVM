module

public import Common.RoundByRound.Strategy
public import Common.Statement.Keccak
public import Common.Statement.Verifier.Transcript
public import Snark.FiatShamir.Compile.Rom.Extract
public import Snark.FiatShamir.Compile.Rom.Prover
public import Snark.FiatShamir.WithHash
public import Snark.FiatShamir.Compile.Rom.Complete

/-!
# The honest computation with its failure

`Rom.honestComp?`: the honest prover's computation in the random-oracle model, `none` where a proof
of work fails; `Rom.honestComp` is it with the empty proof for `none` (`honestComp_eq_getD`).
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier

@[expose] public section

/-- **The specification's honest prover, `none` where it makes no proof**: `Rom.honestComp`
before it stands the empty proof in for `none` (`honestComp_eq_getD`). -/
def _root_.LeanVM.Protocol.Compile.Rom.honestComp? (σ : Seed) (P : VerifierProgram Bool) (S :
    Strategy)
    (fuel : ℕ) : OracleComp KeccakCalls (Option Proof) := do
  let seed ← σ.run callKeccak256 callKeccakF1600
  proveM callKeccak256 callKeccakF1600 P S seed fuel

/-- `Rom.honestComp` is `Rom.honestComp?` with the empty proof for `none`. -/
theorem honestComp_eq_getD (σ : Seed) (P : VerifierProgram Bool) (S : Strategy) (fuel : ℕ) :
    Rom.honestComp σ P S fuel = (·.getD ⟨[], []⟩) <$> Rom.honestComp? σ P S fuel := by
  unfold Rom.honestComp Rom.honestComp?
  rw [map_bind]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

end

end LeanVM.Protocol.EndToEnd.Complete
