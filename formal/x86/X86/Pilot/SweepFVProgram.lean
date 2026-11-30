module

public import X86.Pilot.FvPRet
public import X86.Pilot.FvPOut
public import X86.Pilot.FvPGOp
public import X86.Pilot.FvPHOk
public import X86.Pilot.FvPXAt
public import X86.Pilot.FvPNodeOk
public import X86.Pilot.SweepFTProgram

/-!
# Sweep FV: `leanvm_fv_prove` in the program

`fv_entry::leanvm_fv_prove` (`Leanvm_fv_prove`) by `FvPCuts.spec`: its proved callees discharged by their program
theorems, libc's allocator succeeding; `__aggregate_with` by `SweepNodeProgram.nodeAggregateWith` (given its own
hypotheses: `dispatch`'s contract, the node's unproved callees, its steps); `Program::from` by `isaFrom` and both
`to_bytes` by `toBytes2Lv` and `toBytesLv` (no live block ending at the top of the address space, `Sd.TopOk`); left
as hypotheses: the function's steps (`FvLeft`: the interface's steps but `NodeOk`, `OutOk`, `RetOk` and `ErrOk`,
which `FvPNodeOk`, `FvPOut` and `FvPRet` prove, and the guest's at 0, 157 and 512, `FvPG.g0Ok`, `FvPG.gh0Ok` and
`FvPHd.ghdOk`, a hint record's read, error and exit, `FvPH.hFill`, `FvPH.hErr` and `FvPH.s307`; the decoded data
at the node's call, `FvPNode.NodeX`, by `FvPX.nodeX`) and the node's stack covering its callees' (`1424 + Kc ≤ Kn`).
-/

namespace X86.Pilot

open X86.Pilot.DropCall X86.Pilot.DropCallSeq X86.Pilot.FvPModel

@[expose] public section

/-- The callees' contracts in the program. -/
theorem fvCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk) {M : Ms}
    {Kn Kc D : Nat}
    (hd : DispatchKit.DispatchSpec D) (hy : NodeHyps M.F Kc)
    (hsz : 0 < AllocModel.size) (hK : 328 ≤ Kc) (hns : NodeSteps M.F X86.Code.F.Node_aggregate_with.offset Kn Kc D) :
    FvPCalls.Calls M Kn Kc where
  fill := Spec.at_entry (X86.Code.F.Fill.placed h) X86.Code.F.Fill.entry_at (readerFill h)
  str := Spec.at_entry (X86.Code.F.String.placed h) X86.Code.F.String.entry_at (readerString h hlibc)
  layer := Spec.at_entry (X86.Code.F.Read.placed h) X86.Code.F.Read.entry_at (layerRead h)
  pathRange := Spec.at_entry (X86.Code.F.Scheme_path_range.placed h) X86.Code.F.Scheme_path_range.entry_at
    (pathRange h)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  gOp := Spec.at_entry (X86.Code.F.Grow_one_11.placed h) X86.Code.F.Grow_one_11.entry_at (GrowNN.growOne_11 h hlibc)
  gHint := Spec.at_entry (X86.Code.F.Grow_one_15.placed h) X86.Code.F.Grow_one_15.entry_at
    (GrowNN.growOne_16 h hlibc)
  gSize := Spec.at_entry (X86.Code.F.Grow_one_10.placed h) X86.Code.F.Grow_one_10.entry_at
    (GrowNN.growOne_10 h hlibc)
  gPath := Spec.at_entry (X86.Code.F.Grow_one_22.placed h) X86.Code.F.Grow_one_22.entry_at
    (GrowNN.growOne_23 h hlibc)
  gPhase := Spec.at_entry (X86.Code.F.Grow_one_18.placed h) X86.Code.F.Grow_one_18.entry_at
    (GrowNN.growOne_18 h hlibc)
  gChild := Spec.at_entry (X86.Code.F.Grow_one_9.placed h) X86.Code.F.Grow_one_9.entry_at (GrowNN.growOne_9 h hlibc)
  gX := Spec.at_entry (X86.Code.F.Grow_one_8.placed h) X86.Code.F.Grow_one_8.entry_at (GrowNN.growOne_8 h hlibc)
  gS := Spec.at_entry (X86.Code.F.Grow_one_7.placed h) X86.Code.F.Grow_one_7.entry_at (GrowNN.growOne_7 h hlibc)
  rsF := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  rsE := Spec.at_entry (X86.Code.F.Reserve_3.placed h) X86.Code.F.Reserve_3.entry_at (GrowNN.reserve_3 h hlibc)
  rsK := Spec.at_entry (X86.Code.F.Reserve_4.placed h) X86.Code.F.Reserve_4.entry_at (GrowNN.reserve_4 h hlibc)
  dClaims := Spec.at_entry (X86.Code.F.Ptr_drop_glue_7.placed h) X86.Code.F.Ptr_drop_glue_7.entry_at
    (dropVec2_8 h hlibc)
  dProof := Spec.at_entry (X86.Code.F.Ptr_drop_glue_8.placed h) X86.Code.F.Ptr_drop_glue_8.entry_at
    (dropCall_aggProof h hlibc)
  dProg := Spec.at_entry (X86.Code.F.Ptr_drop_glue_9.placed h) X86.Code.F.Ptr_drop_glue_9.entry_at
    (drop_program h hlibc)
  dChildren := Spec.at_entry (X86.Code.F.Drop_3.placed h) X86.Code.F.Drop_3.entry_at (dropCall_pairs h hlibc)
  dHints := Spec.at_entry (X86.Code.F.Drop_4.placed h) X86.Code.F.Drop_4.entry_at (drop_d4 h hlibc)
  dPaths := Spec.at_entry (X86.Code.F.Drop_7.placed h) X86.Code.F.Drop_7.entry_at (dropLoop_merkle h hlibc)
  dPhases := Spec.at_entry (X86.Code.F.Drop_8.placed h) X86.Code.F.Drop_8.entry_at (dropCall_merkles h hlibc)
  node := Spec.at_entry (X86.Code.F.Node_aggregate_with.placed h) X86.Code.F.Node_aggregate_with.entry_at
    (nodeAggregateWith h hlibc hsz hK hd hy hns)
  tb2 := Spec.at_entry (X86.Code.F.To_bytes_2.placed h) X86.Code.F.To_bytes_2.entry_at (toBytes2Lv h hlibc)
  tb := Spec.at_entry (X86.Code.F.To_bytes.placed h) X86.Code.F.To_bytes.entry_at (toBytesLv h hlibc htop)
  isa := Spec.at_entry (X86.Code.F.From.placed h) X86.Code.F.From.entry_at (isaFrom h hlibc htop)
  mc := memcpy h
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- The interface's steps not yet proved (`FvPCuts.Steps` but the node's, the output's and the exit's two, the guest's
but a hint record's dispatch, size and store into a new group, `FvPH.HLeft`). -/
structure FvLeft [XHost] [AllocModel] (M : Ms) (k K Kn Kc : Nat) : Prop where
  guest : FvPH.HLeft M k K Kn Kc
  dec : FvPCuts.DecOk M k K Kn Kc
  child : FvPCuts.ChildOk M k K Kn Kc
  x : FvPCuts.XOk M k K Kn Kc
  s0 : FvPCuts.S0Ok M k K Kn Kc
  sp : FvPCuts.SpOk M k K Kn Kc
  tb : FvPCuts.TBOk M k K Kn Kc

/-- **`fv_entry::leanvm_fv_prove`**: its contract at its address in the program, its proved callees discharged,
libc's allocator succeeding; given the node's hypotheses (`dispatch`'s contract, its unproved callees, its steps)
and the interface's unproved steps. -/
theorem leanvmFvProveOfParts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {M : Ms} {K Kn Kc D : Nat} (hd : DispatchKit.DispatchSpec D) (hy : NodeHyps M.F Kc)
    (hsz : 0 < AllocModel.size) (hK : 328 ≤ Kc) (hns : NodeSteps M.F X86.Code.F.Node_aggregate_with.offset Kn Kc D)
    (hKc : 1424 + Kc ≤ Kn) (hs : FvLeft M X86.Code.F.Leanvm_fv_prove.offset K Kn Kc) :
    Spec (Host.addrOf X86.Code.F.Leanvm_fv_prove.offset) (FvPDefs.Pre K Kn M) (FvPDefs.Post K M) :=
  FvPCuts.spec (X86.Code.F.Leanvm_fv_prove.placed h) (fvCalls h hlibc htop hd hy hsz hK hns)
    ⟨FvPCuts.guestOk (FvPHd.gSteps (FvPG.gLeft (FvPG.gLeft2 (FvPG.gLeft3 ⟨FvPH.hintOk' (FvPH.hLeft hs.guest)⟩)))),
      hs.dec, hs.child, hs.x,
      hs.s0, hs.sp, FvPNode.nodeOk hKc FvPX.nodeX, hs.tb, FvPOut.outOk, FvPRet.errOk, FvPRet.retOk⟩

end

end X86.Pilot
