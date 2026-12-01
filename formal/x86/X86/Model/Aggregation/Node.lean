module

public import X86.Model.Aggregation.Deferred
public import X86.Model.Aggregation.NodeChild
public import X86.Model.LeanVmCore.Prover
public import X86.Pilot.NodeAggModel

/-!
# The node's callee models (`Fns`) from the Rust models

`ofModels G` is the record `Node::__aggregate_with`'s contract is stated over, each field the model in `X86.Model` of
its callee where one exists, `G`'s field otherwise (a field moves from `G` to its model as the model lands). Today:
`batch` (`Deferred.aggregateDeferredClaims`, over the record's own `count`), `prove` (`LeanVmCore.Prover.prove`, over
its phase callees `D`) and `witC` (`childTask`, the child arm over a machine holding its values, `NodeChild`).
-/

namespace X86.Model.Aggregation.Node

open X86.Pilot.NodeAggModel (Fns)

@[expose] public section

section
variable [X86.XHost]

/-- **The callees' models**: the Rust models where they exist, `G`'s fields elsewhere. -/
noncomputable def ofModels (D : LeanVmCore.Prover.Deps) (G : Fns) : Fns :=
  { G with batch := Deferred.aggregateDeferredClaims G.count, prove := LeanVmCore.Prover.prove D, witC := childTask }

theorem ofModels_batch (D : LeanVmCore.Prover.Deps) (G : Fns) :
    (ofModels D G).batch = Deferred.aggregateDeferredClaims G.count := rfl

theorem ofModels_count (D : LeanVmCore.Prover.Deps) (G : Fns) : (ofModels D G).count = G.count := rfl

theorem ofModels_prove (D : LeanVmCore.Prover.Deps) (G : Fns) : (ofModels D G).prove = LeanVmCore.Prover.prove D :=
  rfl

theorem ofModels_witC (D : LeanVmCore.Prover.Deps) (G : Fns) : (ofModels D G).witC = childTask := rfl

end

end

end X86.Model.Aggregation.Node
