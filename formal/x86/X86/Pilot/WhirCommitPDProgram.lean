module

public import X86.Pilot.WhirCommitPBProgram
public import X86.Pilot.WhirCommitPDB
public import X86.Pilot.WhirCommitPDSC
public import X86.Pilot.WhirCommitPDME
public import X86.Code.F.New_call_30

/-!
# `commit_words` past `encode`'s division, in the program

`WhirCommit.WOk` (`D206` to `A272`, the codeword's items written) at `commit_words`' address (`whirCommitW`):
`__rust_alloc` and `written`'s task (`New_call_30`, `writtenTask`) discharged, `dispatch`'s contract
(`DispatchSpec D`) a hypothesis, the task's 65672 bytes of stack below `dispatch`'s frames within the callees'
stack `SX`, the task's label a 32-bit immediate. `whirCommitWordsPD`: the contract with `RestAOk` (`A272` to the
return) the one step left. `whirCommitWordsPDS`: `transform`'s entry (the division, the asserts, the search for
`split`) proved too, `TopOk` (`top_layers`) and `RestLOk` (the blocks, the tree, the return) left.
`whirCommitWordsPDM`: the return proved too (`MExitOk`), `TopOk`, `BlkOk` (the blocks to the tree's first head) and
`MTurnOk` (a turn of the tree's loop) left.
-/

namespace X86.Pilot

open X86

@[expose] public section

/-- `encode`'s division to the codeword written, in the program. -/
theorem whirCommitW [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX) :
    WhirCommit.WOk SX X86.Code.F.Whir_commit_words.offset := fun _ hpre _ hD206 =>
  (WhirCommit.pdAlloc (X86.Code.F.Whir_commit_words.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hSX hS hpre hD206).bind fun _ hP =>
  WhirCommit.pdDisp (X86.Code.F.Whir_commit_words.placed h) hdisp
    (Spec.at_entry (X86.Code.F.New_call_30.placed h) X86.Code.F.New_call_30.entry_at (writtenTask h)) hz hSX hD
    hpre hP

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, everything up to `written`'s
dispatch proved (`RestAOk`, the steps after it, a hypothesis). -/
theorem whirCommitWordsPD [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (hr : WhirCommit.RestAOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPB h hlibc hdisp hz34 hSX hS (by omega)
    (WhirCommit.pdOk_of (whirCommitW h hlibc hdisp hz30 hSX hS hD) hr)

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, everything up to the blocks'
`Vec` proved but `top_layers` (`TopOk`); the blocks, the tree and the return (`RestLOk`) a hypothesis. -/
theorem whirCommitWordsPDS [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hr : WhirCommit.RestLOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPD h hlibc hdisp hz34 hz30 hSX hS hD
    (WhirCommit.restA_of (fun _ hpre _ hA => WhirCommit.pdS1 (X86.Code.F.Whir_commit_words.placed h) hSX hpre hA)
      (fun _ hpre _ hH => WhirCommit.pdS2 (X86.Code.F.Whir_commit_words.placed h) hSX hpre hH)
      (fun _ hpre _ _ hH => WhirCommit.pdS3 (X86.Code.F.Whir_commit_words.placed h) hSX hpre hH) ht hr)

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, with three steps as hypotheses:
`top_layers` (`TopOk`), the blocks to the tree's loop (`BlkOk`), a turn of the tree's loop (`MTurnOk`). -/
theorem whirCommitWordsPDM [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset)
    (hm : WhirCommit.MTurnOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDS h hlibc hdisp hz34 hz30 hSX hS hD ht
    (WhirCommit.restL_of hb hm fun _ hpre _ hM =>
      WhirCommit.pdMExit (X86.Code.F.Whir_commit_words.placed h) hSX hpre hM)

end

end X86.Pilot
