module

public import X86.Pilot.WhirCommitPCProgram
public import X86.Pilot.FromElemF64LvProgram
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public import X86.Pilot.WhirCommitPCC
public import X86.Pilot.F64Inv
public import X86.Pilot.Memset
public import X86.Pilot.WhirCommitFe64Rg
public import X86.Code.F.New_call_2d27f094
public import X86.Code.F.From_elem_3d89b9f5
public import X86.Code.F.Rustc_rust_alloc_f38707ec

/-!
# `commit_words` up to `standard`'s outer loop, in the program

`WhirCommit.PBOk` at `commit_words`' address (`whirCommitPB`): `__rust_alloc`, `filled`'s task (`New_call_34`),
`from_elem::<F64>` with the registry and `RegInv` kept (`fromElemF64Rg`) and `memset` discharged, libc's allocator
succeeding; `dispatch`'s contract a hypothesis (now `DispatchSpecI D`, proved, from an `Amb` in the precondition), its
frames and `from_elem`'s within the callees' stack `SX`, the task's label a 32-bit immediate. `whirCommitWordsPB`: the
contract with `PDOk` the one step left.
-/

namespace X86.Pilot

@[expose] public section

/-- `<F64 as SpecFromElem>::from_elem` at its address: `fromElemF64Lv` with `RegInv` kept. -/
theorem fromElemF64Rg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_3d89b9f5.offset) FromElemF64.Pre WhirCommit.FE64Rg :=
  FromElemF64.specRg (X86.Code.F.From_elem_3d89b9f5.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
      (specExtendWith2Lv h hlibc))

end

end X86.Pilot
