module

public import X86.Auto.DedupBy
public import X86.Code.Placed

/-!
# `Vec<usize>::dedup_by_key` for `sorted_firsts` in the program (X86/Auto)

`Dedup_by_afb84cc7` (`order.dedup_by_key(|i| &claims[*i])`), its contract as views (`Auto.DedupBy.PreV`/`PostV`): the
vector's indices deduplicated by their claims' 64 bytes, `CovModel.dedup`, which the bridge's `PlanFirsts` relates to
`formal/`'s `sortedFirsts`.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Vec<usize>::dedup_by_key`** in `sorted_firsts`, its contract as views. -/
theorem dedupByV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Dedup_by_afb84cc7.offset) Auto.DedupBy.PreV Auto.DedupBy.PostV :=
  Auto.DedupBy.spec (X86.Code.F.Dedup_by_afb84cc7.placed h)

end

end X86.Pilot
