module

public import X86.Pilot.NodeAggKit
public import X86.Pilot.NodeAggWalks
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym
public import X86.Pilot.NodeAggStepDa2
public import X86.Pilot.NodeAggStepLists7
public import X86.Pilot.NodeAggSortEnd3
public import X86.Pilot.NodeAggWalksSort
public import X86.Pilot.NodeAggXDone2
public import X86.Pilot.NodeAggChild27
public import X86.Sym.Copy
public import X86.Pilot.NodeAggPlan14
public import X86.Pilot.NodeAggWalksPlan2
public import X86.Pilot.NodeAggWalksChild
public import X86.Pilot.SweepST2Program
public import X86.Code.Placed

/-!
# Sweep Node in the program

`Node::__aggregate_with::<StableProver>` (`Node_aggregate_with`) by `NodeAggCuts.spec`: its proved callees discharged
by their program theorems (`Hints::push` by `hintsPushH`, given a nonempty registry and `328 ≤ Kc`), libc's
allocator succeeding; left as hypotheses: `dispatch`'s contract (the pool), the
contracts `NodeAggCallees` states over the models `F` (`Region::plan`, `bytecode_sums`, `from_sums`, `cells`,
`statement_digest`, `da::digest`, `push_count`, `extend`, the pool's task, `aggregate_deferred_claims`,
`prove`; `cells` and `da::digest` are proved, their models still to be equated with `F`'s; and `spec_extend_with`
keeping the registry at a zero capacity's dangling pointer, `specExtendWith`'s proof with `Moved` carried), each
model a function of
everything its callee reads and `none` where the callee does not return normally, so that `NodeHyps` holds for the
models of the binary's callees (with `Kc` at least each callee's stack), and the function's steps
left (`NodeSteps`; the entry, the points' lengths, the root's search, the claim lists, the sort check, both raw
claims' vectors, both plans, the children's vectors and the children's loop up to the sums' copy are proved,
`entryOk`, `lenOk`, `daOk`, `listsOk`, `sortOk`, `sortEndOk`, `resXOk`, `rawXOk`, `xDoneOk`, `resSOk`, `rawSOk`,
`plan1Ok`, `plan2aOk`, `plan2bOk`, `c564Ok`, `c574Ok`, `c579Ok`, `c587Ok`, `c595Ok_of`, `c631nzOk`, `c647Ok`, `c653Ok`).
-/

namespace X86.Pilot

open X86.Pilot.ADCallees X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees

@[expose] public section

end

end X86.Pilot
