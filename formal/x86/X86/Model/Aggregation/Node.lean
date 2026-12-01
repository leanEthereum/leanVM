module

public import X86.Model.Aggregation.Deferred
public import X86.Pilot.NodeAggModel

/-!
# The node's callee models (`Fns`) from the Rust models

`ofModels G` is the record `Node::__aggregate_with`'s contract is stated over, each field the model in `X86.Model` of
its callee where one exists, `G`'s field otherwise (a field moves from `G` to its model as the model lands). Today:
`batch` (`Deferred.aggregateDeferredClaims`, over the record's own `count`).
-/

namespace X86.Model.Aggregation.Node

open X86.Pilot.NodeAggModel (Fns)

@[expose] public section

/-- **The callees' models**: the Rust models where they exist, `G`'s fields elsewhere. -/
noncomputable def ofModels (G : Fns) : Fns := { G with batch := Deferred.aggregateDeferredClaims G.count }

theorem ofModels_batch (G : Fns) : (ofModels G).batch = Deferred.aggregateDeferredClaims G.count := rfl

theorem ofModels_count (G : Fns) : (ofModels G).count = G.count := rfl

end

end X86.Model.Aggregation.Node
