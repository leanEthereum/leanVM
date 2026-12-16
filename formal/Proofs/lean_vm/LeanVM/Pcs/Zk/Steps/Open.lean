module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The open steps of leanPCS's zero knowledge

The three steps not yet proved, stated on the hybrids of `Hybrids.lean`: the Merkle-lazy step's
agreement until `M1` or `M2` (`merkleLazy_untilBad`) and the bound on them (`merkleLazy_bad_le`),
and the bound on the words' step's bad event (`trimBad_le`). Each is replaced by its proof in the
file its `TODO` names.
-/

-- While the steps below are `sorry`.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- **`H1` and `H2` agree until a bad event**: `romWorld` and the Merkle-lazy world output `true`
with probabilities within that of `M1` or `M2` in the Merkle-lazy world, both ways. -/
theorem merkleLazy_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← hybrid2 distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ∧
      Pr{let b ← hybrid2 distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] := by
  sorry -- TODO(Steps/MerkleUntilBad.lean: merkleLazy_untilBad_proved)

/-- **The bad events of the Merkle-lazy world are unlikely**, for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`. -/
theorem merkleLazy_bad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ≤
      ENNReal.ofReal (lazyError Q) := by
  sorry -- TODO(Steps/MerkleBad.lean: merkleLazy_bad_le_proved)

/-- **The bad event of the words' step is unlikely**, for a distinguisher of at most `Q` calls of
`π` and `π⁻¹`. -/
theorem trimBad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ≤
      ENNReal.ofReal (trimError Q) := by
  sorry -- TODO(Steps/TrimBad.lean: trimBad_le_proved)

end LeanPcs.Zk

end
