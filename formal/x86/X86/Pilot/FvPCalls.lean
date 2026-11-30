module

public import X86.Pilot.FvPDefs
public import X86.Pilot.SweepNodeProgram
public import X86.Pilot.SweepTBProgram
public import X86.Pilot.SweepTB2LvProgram
public import X86.Pilot.SweepPS3Program
public import X86.Pilot.SweepJProgram
public import X86.Pilot.DropCall2Program
public import X86.Pilot.DropCall5Program
public import X86.Pilot.DropLoopProgram
public import X86.Code.F.Fill
public import X86.Code.F.String
public import X86.Code.F.Read
public import X86.Code.F.Scheme_path_range
public import X86.Code.F.To_bytes
public import X86.Code.F.To_bytes_2
public import X86.Code.F.Node_aggregate_with
public import X86.Code.F.From

/-!
# `leanvm_fv_prove`'s callees

`Calls`: the contracts of the functions `leanvm_fv_prove` calls, as their program theorems state them, at their
labels: `Reader::fill`, `Reader::string`, `LayerSignature::read`, `path_range`, the vectors' `grow_one` and
`reserve`, `__rust_alloc`, the drops (`AggregateClaims`, `AggregateProof`, `Program`, the children's vector, the
hints', the Merkle paths'), `memcpy`, libc's `malloc` and `free`; `__aggregate_with` over the node's models `M.F`
(`Kn` bytes of stack, `Kc` for its callees); `AggregateClaims::to_bytes` and `AggregateProof::to_bytes`, each keeping
every registry entry at a byte of data memory at its entry; `Program::from` (`IsaFrom`'s contract).
-/

namespace X86.Pilot.FvPCalls

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropCall X86.Pilot.DropCallSeq X86.Pilot.FvPModel

@[expose] public section

/-- **The callees' contracts.** -/
structure Calls [XHost] [AllocModel] (M : Ms) (Kn Kc : Nat) : Prop where
  fill : Spec (Labels.label X86.Code.F.Fill.sym) ReaderFill.Pre ReaderFill.Post
  str : Spec (Labels.label X86.Code.F.String.sym) RdStr.Pre RdStr.Post
  layer : Spec (Labels.label X86.Code.F.Read.sym) LayerRead.Pre LayerRead.Post
  pathRange : Spec (Labels.label X86.Code.F.Scheme_path_range.sym) PathRange.Pre PathRange.Post
  ra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (NonNull RustAlloc.Post)
  gOp : Spec (Labels.label X86.Code.F.Grow_one_11.sym) (GrowOne.PreNN 8 40) (GrowOne.Post 8 40)
  gHint : Spec (Labels.label X86.Code.F.Grow_one_15.sym) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32)
  gSize : Spec (Labels.label X86.Code.F.Grow_one_10.sym) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4)
  gPath : Spec (Labels.label X86.Code.F.Grow_one_22.sym) (GrowOne.PreNN 8 56) (GrowOne.Post 8 56)
  gPhase : Spec (Labels.label X86.Code.F.Grow_one_18.sym) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)
  gChild : Spec (Labels.label X86.Code.F.Grow_one_9.sym) (GrowOne.PreNN 8 160) (GrowOne.Post 8 160)
  gX : Spec (Labels.label X86.Code.F.Grow_one_8.sym) (GrowOne.PreNN 4 2468) (GrowOne.Post 4 2468)
  gS : Spec (Labels.label X86.Code.F.Grow_one_7.sym) (GrowOne.PreNN 4 7804) (GrowOne.Post 4 7804)
  rsF : Spec (Labels.label X86.Code.F.Reserve_2.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  rsE : Spec (Labels.label X86.Code.F.Reserve_3.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  rsK : Spec (Labels.label X86.Code.F.Reserve_4.sym) (Reserve.PreNN 8 8) (Reserve.Post 8 8)
  dClaims : Spec (Labels.label X86.Code.F.Ptr_drop_glue_7.sym) DropVec2.Pre DropVec2.Post
  dProof : Spec (Labels.label X86.Code.F.Ptr_drop_glue_8.sym) (DropCallSeq.Pre aggProof aggProofC)
    (DropCallSeq.Post aggProof aggProofC)
  dProg : Spec (Labels.label X86.Code.F.Ptr_drop_glue_9.sym) DropPgm.Pre DropPgm.Post
  dChildren : Spec (Labels.label X86.Code.F.Drop_3.sym) (DropCallLoop.Pre DropCallLoop.pairs3 pairsC)
    (DropCallLoop.Post DropCallLoop.pairs3 pairsC)
  dHints : Spec (Labels.label X86.Code.F.Drop_4.sym) Drop4.Pre Drop4.Post
  dPaths : Spec (Labels.label X86.Code.F.Drop_7.sym) (DropLoop.Pre DropLoop.merkle) (DropLoop.Post DropLoop.merkle)
  dPhases : Spec (Labels.label X86.Code.F.Drop_8.sym) (DropCallLoop.Pre DropCallLoop.merkles merklesC)
    (DropCallLoop.Post DropCallLoop.merkles merklesC)
  node : Spec (Labels.label X86.Code.F.Node_aggregate_with.sym) (NodeAggDefs.Pre Kn Kc M.F) (NodeAggDefs.Post Kn M.F)
  tb2 : Spec (Labels.label X86.Code.F.To_bytes_2.sym) ToBytes2.Pre
    (fun m m' => ToBytes2.Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q)
  tb : Spec (Labels.label X86.Code.F.To_bytes.sym) ToBytes.Pre
    (fun m m' => ToBytes.Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q)
  isa : Spec (Labels.label X86.Code.F.From.sym) IsaFrom.Pre IsaFrom.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  mal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

end

end X86.Pilot.FvPCalls
