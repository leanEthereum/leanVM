module

public import LeanVM.Pcs.Zk.Step.M2Defs
public import LeanVM.Pcs.Zk.Step.MerkleDefs
public import LeanVM.Pcs.Zk.Shapes

/-!
# The planted leaves of the logged world are those of the masks

`prEvent_m2_le`: in the Merkle-lazy world on the honest table, the leaves of the planted trees
of the log are, in order, those of the first masks the commitment tries, so two of them are equal
(`M2`) with at most the probability that two leaves among those of all the masks are
(`PlantedCollide`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol
open OracleComp
open scoped ENNReal

set_option warningAsError false in
/-- **`M2` from the masks**: a bound on the probability that two leaves among those of all the
masks are equal, at every shape of the layout, bounds the probability of `M2`. -/
theorem prEvent_m2_le {ε : ℝ≥0∞}
    (h : ∀ (n logInvRate : Nat) (data : Vector K (2 ^ n)), ZkValid n logInvRate →
      Pr{let masks ← masksLaw (n + 2)}[PlantedCollide n logInvRate data masks] ≤ ε)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let z ← lazyWorldLogged distinguisher}[M2 z.2] ≤ ε := by
  -- TODO(ZK, WP-M2)
  sorry

end LeanPcs.Zk

end
