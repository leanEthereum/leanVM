/-
  Zkvm.EndToEnd.Sound.Runs

  The shape of the first phases' runs of the compiled verifier; its extracted runs are
  `Snark/Compiler/FiatShamir/Rom/Runs.lean`'s.
-/

module

public import Zkvm.Verifier.Claims
import Pcs.FiatShamir.Compile.SpecRules.CommitStack
public import Snark.FiatShamir.Compile.Rom.History
public import Snark.Compiler.FiatShamir.Rom.Runs
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
public import Isa.Semantics.Lemmas
public import Pcs.Statement.Scheme
public import Zkvm.Extraction.Defs
public import Zkvm.Facts.Verifier
public import Zkvm.FiatShamir.WithHash

/-!
# Runs of the compiled verifier

The extracted history of an accepted run (`xrun_after`, `after_extractedHistory`) is
`Snark/Compiler/FiatShamir/Rom/Runs.lean`'s.

* `readSizes_ne_ret`: the announced sizes are read (the stack's root's runs are
  `commitStack_after_ret`, `Pcs/FiatShamir/Compile/SpecRules/CommitStack.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## The first phases' runs -/

/-- The announced sizes are read: `readAnnouncedSizes` does not return without an event. -/
theorem readSizes_ne_ret (bytecode : List K) (a : Layout × ℕ) : readAnnouncedSizes bytecode ≠ .ret
    a := by
  intro h
  obtain ⟨x, hx, -⟩ := bind_eq_ret_iff h
  rw [show 2 + tables.length = 7 + 1 from rfl] at hx
  simp [VerifierProgram.readScalars, VerifierProgram.readScalar, VerifierProgram.bind] at hx

end
end LeanVM.Protocol.EndToEnd.Sound
