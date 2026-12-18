module

public import LeanVM.Pcs.Zk.Step.MerkleLog

/-!
# `H1` and the Merkle-lazy world agree until a bad event

`merkleLazy_untilBad`: `romWorld` and the Merkle-lazy world on the honest table output `true`
with probabilities within that of `M1` or `M2` in the Merkle-lazy world's log.
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

set_option warningAsError false in
/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
theorem merkleLazy_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false realPick distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ∧
      Pr{let b ← lazyWorld false realPick distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] := by
  -- TODO(ZK, WP-M1): the coupled run, ported from the previous protocol's `Steps/Merkle*`.
  sorry

end LeanPcs.Zk

end
