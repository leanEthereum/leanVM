/-
  Zkvm.EndToEnd.LeanVM

  The completeness error of the leanVM verifier, the random-oracle theorem's, and its numbers: a step of the completeness proof of `Security/LeanVm.lean`.
-/

module

import Zkvm.EndToEnd.LeanVMSound
public import Zkvm.EndToEnd.Complete.Statement
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.Polynomial.FrobeniusContraction
public import ArkLib.Data.Polynomial.ResultantDegree
public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic

/-!
# leanVM, end to end

The statements are in leanVM's trees: the ISA, the extractor and the main theorem in `leanvm/Security/`
(`Security/LeanVm.lean`), the verifier and the commitment scheme's verifier programs in `leanvm/Spec/`,
the commitment scheme's security in `leanvm/Theory/Pcs/`; they import no proof.
Completeness is an instance of the generic Fiat-Shamir transform's (`Zkvm/Prover/Complete.lean`), its bound the random-oracle error and the random-permutation transfer's (`Zkvm/EndToEnd/LeanVMRpm.lean`), and knowledge soundness is an instance of the
generic Fiat-Shamir theorem (`Zkvm/EndToEnd/Instance.lean`), its numbers in
`Zkvm.EndToEnd.ErrorBounds`.

**The completeness error**: the statement's `completenessError fuel` is the random-oracle theorem's (`completenessError_eq`), below `2^-257` at a fuel of `2^35` nonces per proof of work (`completenessError_le`).

**Scope and trust.**

* A proof is the Rust verifier's `Proof`: the scalar stream and one full Merkle path per query,
  with its position, grouped in phases (`Spec/Common/Verifier/Transcript.lean`). Its wire encoding, which
  prunes the paths, is the statement's `Proof.fromBytes` / `Proof.toBytes`, proved to invert each
  other in `Zkvm/Wire/`.
* That `verifier` is the Rust verifier is test evidence: it accepts the Rust prover's proofs,
  and on mutated proofs it gives the Rust verifier's verdict every time
  (`scripts/fuzz-verifier.py`).
* Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace LeanVM

open LeanVM.Protocol.EndToEnd
open scoped ENNReal

@[expose] public section

/-! ## The completeness error -/

/-- The statement's completeness error is the random-oracle theorem's,
`(13710 + 54825 · (2^29 + 2·fuel + 2)) · (1 - 2^-27 · (1 - 2^-64))^fuel`. -/
theorem completenessError_eq (fuel : ℕ) :
    completenessError fuel = Complete.completenessError fuel :=
  Complete.completenessError_eq fuel

/-- **The numbers**: at a fuel of `2^35` nonces per proof of work, the completeness error is
below `2^-257`. -/
theorem completenessError_le : completenessError (2 ^ 35) ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 :=
  LeanVM.Protocol.EndToEnd.Complete.completenessError_two_pow_35_le

end
end LeanVM
