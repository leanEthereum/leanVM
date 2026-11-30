module

public import X86.Pilot.WhirCommitPCProgram
public import X86.Pilot.FromElemF64LvProgram
public import X86.Pilot.WhirCommitPBE
public import X86.Pilot.WhirCommitFe64Rg
public import X86.Code.F.New_call_34
public import X86.Code.F.From_elem_3
public import X86.Code.F.Rustc_rust_alloc

/-!
# `commit_words` up to `standard`'s outer loop, in the program

`WhirCommit.PBOk` at `commit_words`' address (`whirCommitPB`): `__rust_alloc`, `filled`'s task (`New_call_34`),
`from_elem::<F64>` with the registry and `RegInv` kept (`fromElemF64Rg`) and `memset` discharged, libc's allocator
succeeding; `dispatch`'s contract (`DispatchSpec D`) a hypothesis, its frames and `from_elem`'s within the callees'
stack `SX`, the task's label a 32-bit immediate. `whirCommitWordsPB`: the contract with `PDOk` the one step left.
-/

namespace X86.Pilot

@[expose] public section

/-- `<F64 as SpecFromElem>::from_elem` at its address: `fromElemF64Lv` with `RegInv` kept. -/
theorem fromElemF64Rg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_3.offset) FromElemF64.Pre WhirCommit.FE64Rg :=
  FromElemF64.specRg (X86.Code.F.From_elem_3.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_2.placed h) X86.Code.F.Spec_extend_with_2.entry_at
      (specExtendWith2Lv h hlibc))

/-- The steps before `standard`'s outer loop inside `commit_words`, in the program. -/
theorem whirCommitPB [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 8 ≤ SX) :
    WhirCommit.PBOk SX X86.Code.F.Whir_commit_words.offset :=
  WhirCommit.pbOk (X86.Code.F.Whir_commit_words.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc)) hdisp
    (Spec.at_entry (X86.Code.F.New_call_34.placed h) X86.Code.F.New_call_34.entry_at (filled32Task h)) hz
    (Spec.at_entry (X86.Code.F.From_elem_3.placed h) X86.Code.F.From_elem_3.entry_at (fromElemF64Rg h hlibc))
    (memset h) hSX hS hD

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, everything but the steps after
`encode`'s division proved (`PDOk` a hypothesis). -/
theorem whirCommitWordsPB [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 8 ≤ SX)
    (hd : WhirCommit.PDOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPC h hSX (whirCommitPB h hlibc hdisp hz hSX hS hD) hd

end

end X86.Pilot
