module

public import NativeRustcVmX64.Top.Assembly.VerifyExecution
public import NativeRustcVmX64.Top.Seed
public import NativeRustcVmX64.Top.Verify
public import NativeRustcVmX64.Top.Leanvm
public import NativeVm.Equiv.Verify

/-!
# The end-to-end x86-64 verifier theorem

`asm_correct` proves rustc's raw `leanvm_verify` assembly against `verifyWith`, the statement's
verifier, under its Rust safety contract (`EntryPre`, with the program area holding
`NativeVm.Model.prepare bytecode`), its ABI stack and return address, and loader facts including
the reached GOT slots. The entry's checks (`Checks`) guard the result, which is otherwise `0`; every
callee contract is discharged by its assembly proof; only the working area and the stack frame
change. The model's verdict is `verifyWith`'s by `NativeVm.Equiv.verify_eq`.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem seed : Spec (Kraken.label! NativeRustcVmX64.Vm.Seed.entryLabel) SeedPre SeedPost :=
  Top.Seed.seed_spec (placed_Seed hP) (memset hP) (keccakF hP) (memcpy hP)

theorem verify : ∀ a bytes, Spec (Kraken.label! NativeRustcVmX64.Vm.Verify.entryLabel) (VerifyPre a bytes)
    (VerifyPost bytes) :=
  Top.Verify.verify_spec (placed_Verify hP) (seed hP) (memcpy hP) (verifyExecution hP)

theorem leanvmVerify : ∀ a bytes words pub, Spec (Kraken.label! NativeRustcVmX64.Vm.LeanvmVerify.entryLabel)
    (LeanvmVerifyPre a bytes words pub) (LeanvmVerifyPost a bytes words pub) :=
  Top.Leanvm.leanvmVerify_spec (placed_LeanvmVerify hP) (verify hP)

end

end NativeRustcVmX64.Assembly

namespace NativeRustcVmX64.VmVerifier

open NativeRustcX64 NativeVm NativeRustcVm NativeRustcVm.Top

public section

variable [Host]

/-- **The complete verifier returns `verifyWith`'s verdict** in RAX (`0` when an entry check
fails), pops its return address, preserves the caller's saved state, and changes no byte outside
the working area and its stack frame. -/
theorem asm_correct (hP : VmAsm.Statement.X64.AllPlaced)
    {bytes : List UInt8} {bytecode : List UInt64} {pub : Vector UInt64 4}
    {a : NativeVm.Entry.Areas} {m : MachineData}
    (hin : NativeVm.Entry.EntryPre m.dmem (ctxOf m) a bytes (Model.prepare bytecode) pub)
    (hbc : bytecode.length < 2 ^ 64)
    (hstack : StackOk m leanvmVerifyStack) (hrod : RodataAt m leanvmVerifyStack)
    (hapS : ApartFrom (entryRegions (ctxOf m) a bytes.length (Model.prepare bytecode).length)
      (stackBelow m leanvmVerifyStack) (leanvmVerifyStack + 8))
    (hapR : ∀ r ∈ entryRegions (ctxOf m) a bytes.length (Model.prepare bytecode).length,
      0 < r.size → RodataApart r.addr r.size)
    (hgot : GotAt m leanvmVerifyStack
      ((entryRegions (ctxOf m) a bytes.length (Model.prepare bytecode).length).map
        (fun r ↦ (r.addr, r.size)) ++ rodataAreas) ["memcpy", "memset"]) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      reg st.data .rax = (if Checks a bytes.length (Model.prepare bytecode).length
        then verdictWord bytes bytecode pub else 0).toBitVec ∧
      NativeRustcVm.SameOutside m.dmem st.data.dmem
        (InAny [⟨a.work.toBitVec, workAreaBytes⟩, frameR m leanvmVerifyStack]) ∧
      Saved m st.data) ⟨m, Kraken.label! NativeRustcVmX64.Vm.LeanvmVerify.entryLabel⟩ := by
  refine Eventually.mono (Assembly.leanvmVerify hP a bytes (Model.prepare bytecode) pub m
    ⟨hstack, hrod, hin, hapS, hapR, hgot⟩) fun st ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, ?_, h4, h5⟩
  rw [h3, Equiv.verify_eq bytecode pub bytes hbc]
  rfl

end

end NativeRustcVmX64.VmVerifier
