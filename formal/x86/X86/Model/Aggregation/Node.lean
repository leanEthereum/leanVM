module

public import X86.Model.Aggregation.Deferred
public import X86.Model.LeanVmCore.Prover
public import X86.Pilot.NodeAggModel

/-!
# The node's callee models (`Fns`) from the Rust models

`ofModels G` is the record `Node::__aggregate_with`'s contract is stated over, each field the model in `X86.Model` of
its callee where one exists, `G`'s field otherwise (a field moves from `G` to its model as the model lands). Today:
`batch` (`Deferred.aggregateDeferredClaims`, over the record's own `count`) and `prove` (`LeanVmCore.Prover.prove`,
over its phase callees `D`).
-/

namespace X86.Model.Aggregation.Node

open X86.Pilot.NodeAggModel (Fns)

@[expose] public section

/-- **The callees' models**: the Rust models where they exist, `G`'s fields elsewhere. -/
noncomputable def ofModels (D : LeanVmCore.Prover.Deps) (G : Fns) : Fns :=
  { G with batch := Deferred.aggregateDeferredClaims G.count, prove := LeanVmCore.Prover.prove D }

theorem ofModels_batch (D : LeanVmCore.Prover.Deps) (G : Fns) :
    (ofModels D G).batch = Deferred.aggregateDeferredClaims G.count := rfl

theorem ofModels_count (D : LeanVmCore.Prover.Deps) (G : Fns) : (ofModels D G).count = G.count := rfl

theorem ofModels_prove (D : LeanVmCore.Prover.Deps) (G : Fns) : (ofModels D G).prove = LeanVmCore.Prover.prove D :=
  rfl

end

end X86.Model.Aggregation.Node
