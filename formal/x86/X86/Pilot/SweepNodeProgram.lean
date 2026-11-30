module

public import X86.Pilot.NodeAggStepEntry
public import X86.Pilot.NodeAggStepLen2
public import X86.Pilot.NodeAggStepDa4
public import X86.Pilot.NodeAggStepLists9
public import X86.Pilot.NodeAggSortEnd5
public import X86.Pilot.NodeAggRawS4
public import X86.Pilot.NodeAggPlan17
public import X86.Pilot.NodeAggChild30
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

/-- The unproved callees' contracts at their addresses, over the models `F` with `Kc` bytes of stack each. -/
structure NodeHyps [XHost] [AllocModel] (F : Fns) (Kc : Nat) : Prop where
  plan : Spec (Host.addrOf X86.Code.F.Plan.offset) (PlanH.Pre F Kc) (PlanH.Post F Kc)
  bsums : Spec (Host.addrOf X86.Code.F.Deferred_bytecode_sums.offset) (BSumsH.Pre F Kc) (BSumsH.Post F Kc)
  fsums : Spec (Host.addrOf X86.Code.F.From_sums.offset) (FromSumsH.Pre F Kc) (FromSumsH.Post F Kc)
  cells : Spec (Host.addrOf X86.Code.F.Cells.offset) (CellsH.Pre Kc) (CellsH.Post F Kc)
  sd : Spec (Host.addrOf X86.Code.F.Statement_statement_digest.offset) (SdH.Pre F Kc) (SdH.Post F Kc)
  da : Spec (Host.addrOf X86.Code.F.Da_digest.offset) (DaH.Pre F Kc) (DaH.Post F Kc)
  pushCount : ∀ hs, Spec (Host.addrOf X86.Code.F.Push_count.offset) (PushCountH.Pre Kc hs) (PushCountH.Post F Kc hs)
  extend : ∀ hs os, Spec (Host.addrOf X86.Code.F.Extend.offset) (ExtendH.Pre Kc hs os) (ExtendH.Post Kc hs os)
  task : Spec (Host.addrOf X86.Code.F.New_call.offset) (TaskH.Pre F) (TaskH.Post F)
  batch : Spec (Host.addrOf X86.Code.F.Deferred_aggregate_deferred_claims.offset) (BatchH.Pre F Kc) (BatchH.Post F Kc)
  prove : ∀ v hs, Spec (Host.addrOf X86.Code.F.Prove_2.offset) (ProveH.Pre F Kc v hs) (ProveH.Post F Kc hs)
  /-- `spec_extend_with` keeping the registry at a zero capacity's dangling pointer: `specExtendWith`'s proof with
  `grow_amortized`'s `Moved` carried to the end. -/
  sew : Spec (Host.addrOf X86.Code.F.Spec_extend_with.offset) SpecExtendWith.Pre NodeAggCuts.SewPost

/-- The callees' contracts in the program, given the unproved ones and `dispatch`'s. -/
theorem nodeCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {F : Fns} {Kc D : Nat}
    (hsz : 0 < AllocModel.size) (hK : 328 ≤ Kc) (hd : DispatchKit.DispatchSpec D) (hy : NodeHyps F Kc) :
    NodeAggCuts.Calls F Kc D where
  plan := Spec.at_entry (X86.Code.F.Plan.placed h) X86.Code.F.Plan.entry_at hy.plan
  bsums := Spec.at_entry (X86.Code.F.Deferred_bytecode_sums.placed h) X86.Code.F.Deferred_bytecode_sums.entry_at
    hy.bsums
  fsums := Spec.at_entry (X86.Code.F.From_sums.placed h) X86.Code.F.From_sums.entry_at hy.fsums
  cells := Spec.at_entry (X86.Code.F.Cells.placed h) X86.Code.F.Cells.entry_at hy.cells
  sd := Spec.at_entry (X86.Code.F.Statement_statement_digest.placed h)
    X86.Code.F.Statement_statement_digest.entry_at hy.sd
  da := Spec.at_entry (X86.Code.F.Da_digest.placed h) X86.Code.F.Da_digest.entry_at hy.da
  push hs := Spec.at_entry (X86.Code.F.Push.placed h) X86.Code.F.Push.entry_at (hintsPushH h hlibc hsz hK hs)
  pushCount hs := Spec.at_entry (X86.Code.F.Push_count.placed h) X86.Code.F.Push_count.entry_at (hy.pushCount hs)
  extend hs os := Spec.at_entry (X86.Code.F.Extend.placed h) X86.Code.F.Extend.entry_at (hy.extend hs os)
  task := Spec.at_entry (X86.Code.F.New_call.placed h) X86.Code.F.New_call.entry_at hy.task
  batch := Spec.at_entry (X86.Code.F.Deferred_aggregate_deferred_claims.placed h)
    X86.Code.F.Deferred_aggregate_deferred_claims.entry_at hy.batch
  prove v hs := Spec.at_entry (X86.Code.F.Prove_2.placed h) X86.Code.F.Prove_2.entry_at (hy.prove v hs)
  dsp := hd
  clists := Spec.at_entry (X86.Code.F.Statement_claim_lists.placed h) X86.Code.F.Statement_claim_lists.entry_at
    (claimLists h hlibc)
  ccells := Spec.at_entry (X86.Code.F.Statement_claim_cells.placed h) X86.Code.F.Statement_claim_cells.entry_at
    (claimCells h hlibc)
  split := Spec.at_entry (X86.Code.F.Statement_list_split.placed h) X86.Code.F.Statement_list_split.entry_at
    (listSplit h hlibc)
  h2s := Spec.at_entry (X86.Code.F.Merkle_hash_to_scalars.placed h) X86.Code.F.Merkle_hash_to_scalars.entry_at
    (hashToScalars h)
  gp := Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)
  tv := Spec.at_entry (X86.Code.F.To_vec.placed h) X86.Code.F.To_vec.entry_at (toVec h hlibc)
  cl := Spec.at_entry (X86.Code.F.Clone.placed h) X86.Code.F.Clone.entry_at (vecClone h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  rs1 := Spec.at_entry (X86.Code.F.Reserve.placed h) X86.Code.F.Reserve.entry_at (GrowNN.reserve h hlibc)
  rs2 := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  g5 := Spec.at_entry (X86.Code.F.Grow_one_5.placed h) X86.Code.F.Grow_one_5.entry_at (GrowNN.growOne_5 h hlibc)
  g6 := Spec.at_entry (X86.Code.F.Grow_one_6.placed h) X86.Code.F.Grow_one_6.entry_at (GrowNN.growOne_6 h hlibc)
  sew := Spec.at_entry (X86.Code.F.Spec_extend_with.placed h) X86.Code.F.Spec_extend_with.entry_at hy.sew
  fe := Spec.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at (fromElemF128 h hlibc)
  fi := Spec.at_entry (X86.Code.F.From_iter_2.placed h) X86.Code.F.From_iter_2.entry_at (fromIter2 h hlibc)
  me := Spec.at_entry (X86.Code.F.Map_err.placed h) X86.Code.F.Map_err.entry_at (mapErr h hlibc)
  d3 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_3.placed h) X86.Code.F.Ptr_drop_glue_3.entry_at
    (dropLoop_claims h hlibc)
  d4 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_4.placed h) X86.Code.F.Ptr_drop_glue_4.entry_at (dropFields_5 h hlibc)
  d5 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_5.placed h) X86.Code.F.Ptr_drop_glue_5.entry_at
    (dropCall_vecPairs h hlibc)
  d6 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_6.placed h) X86.Code.F.Ptr_drop_glue_6.entry_at (drop_glue7 h hlibc)
  dmem := Spec.at_entry (X86.Code.F.Mem_drop.placed h) X86.Code.F.Mem_drop.entry_at (drop_mem h hlibc)
  dv := Spec.at_entry (X86.Code.F.Drop.placed h) X86.Code.F.Drop.entry_at (dropLoop_pairs h hlibc)
  dv5 := Spec.at_entry (X86.Code.F.Drop_5.placed h) X86.Code.F.Drop_5.entry_at (drop_d5 h hlibc)
  mc := memcpy h
  mal := hlibc.mallocOk
  fr := hlibc.free
  sz := hsz
  kc := hK

/-- The interface's steps not yet proved. -/
structure NodeSteps [XHost] [AllocModel] (F : Fns) (k K Kc D : Nat) : Prop where
  c663 : NodeAggCuts.C663Ok F k K Kc D
  c671 : NodeAggCuts.C671Ok F k K Kc D
  disp : NodeAggCuts.DispOk F k K Kc D
  scan : NodeAggCuts.ScanOk F k K Kc D
  reg : NodeAggCuts.RegOk F k K Kc D
  dup : NodeAggCuts.DupOk F k K Kc D
  raw : NodeAggCuts.RawOk F k K Kc D
  wit : NodeAggCuts.WitOk F k K Kc D
  exit : NodeAggCuts.ExitOk F k K Kc D

theorem NodeSteps.steps [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} (h : NodeSteps F k K Kc D) :
    NodeAggCuts.Steps F k K Kc D :=
  ⟨NodeAggStepEntry.entryOk, NodeAggStepLen.lenOk, NodeAggStepDa.daOk, NodeAggStepLists.listsOk, NodeAggSort.sortOk,
    NodeAggSortEnd.sortEndOk, NodeAggRaw.resXOk, NodeAggRaw.rawXOk,
    NodeAggRaw.xDoneOk, NodeAggRaw.resSOk, NodeAggRaw.rawSOk, NodeAggCuts.planOk_of NodeAggPlan.plan1Ok
      (NodeAggCuts.plan2Ok_of NodeAggPlan.plan2aOk NodeAggPlan.plan2bOk),
    NodeAggCuts.childOk_of ⟨NodeAggChild.c564Ok, NodeAggChild.c574Ok, NodeAggChild.c579Ok,
      NodeAggChild.c587Ok, NodeAggChild.c595Ok_of NodeAggChild.c631nzOk, NodeAggChild.c647Ok,
      NodeAggChild.c653Ok, h.c663, h.c671⟩, h.disp, h.scan, h.reg,
    h.dup, h.raw,
    h.wit, h.exit⟩

/-- `aggregation::node::__aggregate_with::<StableProver>`: its contract at its address in the program, its proved
callees discharged, libc's allocator succeeding; given `dispatch`'s contract, the unproved callees' (`NodeHyps`) and
the interface's steps left (`NodeSteps`). -/
theorem nodeAggregateWith [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {F : Fns}
    {K Kc D : Nat} (hsz : 0 < AllocModel.size) (hK : 328 ≤ Kc) (hd : DispatchKit.DispatchSpec D) (hy : NodeHyps F Kc)
    (hs : NodeSteps F X86.Code.F.Node_aggregate_with.offset K Kc D) :
    Spec (Host.addrOf X86.Code.F.Node_aggregate_with.offset) (NodeAggDefs.Pre K Kc F) (NodeAggDefs.Post K F) :=
  NodeAggCuts.spec (X86.Code.F.Node_aggregate_with.placed h) (nodeCalls h hlibc hsz hK hd hy) hs.steps

end

end X86.Pilot
