module

public import NativeRustcVmArm.Top.Assembly.VerifyExecution
public import NativeRustcVmArm.Top.Seed
public import NativeRustcVmArm.Top.Verify
public import NativeRustcVmArm.Top.Leanvm
public import NativeVm.Equiv.Verify

/-!
# The end-to-end AArch64 verifier theorem

`asm_correct` proves rustc's raw `leanvm_verify` assembly against `verifyWith`, the statement's
verifier, under its Rust safety contract (`EntryPre`, with the program area holding
`NativeVm.Model.prepare bytecode`), its AAPCS64 stack and return address, and the loader's
read-only data. The entry's checks (`Checks`) guard the result, which is otherwise `0`; every
callee contract is discharged by its assembly proof; only the working area and the stack frame
change. The model's verdict is `verifyWith`'s by `NativeVm.Equiv.verify_eq`.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem seed : Spec (Kraken.label! NativeRustcVmArm.Vm.Seed.entryLabel) SeedPre SeedPost :=
  Top.Seed.seed_spec (placed_Seed hP) (memset hP) (keccakF hP) (memcpy hP)

theorem verify : ∀ a bytes, Spec (Kraken.label! NativeRustcVmArm.Vm.Verify.entryLabel) (VerifyPre a bytes)
    (VerifyPost bytes) :=
  Top.Verify.verify_spec (placed_Verify hP) (seed hP) (memcpy hP) (memset hP) (verifyExecution hP)

theorem leanvmVerify : ∀ a bytes words pub, Spec (Kraken.label! NativeRustcVmArm.Vm.LeanvmVerify.entryLabel)
    (LeanvmVerifyPre a bytes words pub) (LeanvmVerifyPost a bytes words pub) :=
  Top.Leanvm.leanvmVerify_spec (placed_LeanvmVerify hP) (verify hP)

end

end NativeRustcVmArm.Assembly

namespace NativeRustcVmArm.VmVerifier

open NativeRustcArm NativeVm NativeRustcVm NativeRustcVm.Top

public section

variable [NativeRustcArm.Host]

/-- **The complete verifier returns `verifyWith`'s verdict** in X0 (`0` when an entry check
fails), returns to X30, preserves the caller's saved state, and changes no byte outside the
working area and its stack frame. -/
theorem asm_correct (hP : VmAsm.Statement.Arm.AllPlaced)
    {bytes : List UInt8} {bytecode : List UInt64} {pub : Vector UInt64 4}
    {a : NativeVm.Entry.Areas} {m : MachineData}
    (hin : NativeVm.Entry.EntryPre m.dmem m.regs.X0 a bytes (Model.prepare bytecode) pub)
    (hbc : bytecode.length < 2 ^ 64)
    (hstack : StackOk m leanvmVerifyStack) (hrod : RodataAt m leanvmVerifyStack)
    (hapS : ApartFrom (entryRegions m.regs.X0 a bytes.length (Model.prepare bytecode).length)
      (stackBelow m leanvmVerifyStack) leanvmVerifyStack)
    (hapR : ∀ r ∈ entryRegions m.regs.X0 a bytes.length (Model.prepare bytecode).length,
      0 < r.size → RodataApart r.addr r.size) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf m ∧
      st.data.regs.X0 = (if Checks a bytes.length (Model.prepare bytecode).length
        then verdictWord bytes bytecode pub else 0) ∧
      NativeRustcVm.SameOutside m.dmem st.data.dmem
        (InAny [⟨a.work.toBitVec, workAreaBytes⟩, stackR m leanvmVerifyStack]) ∧
      Saved m st.data) ⟨m, Kraken.label! NativeRustcVmArm.Vm.LeanvmVerify.entryLabel⟩ := by
  refine Eventually.mono (Assembly.leanvmVerify hP a bytes (Model.prepare bytecode) pub m
    ⟨hstack, hrod, hin, hapS, hapR⟩) fun st ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, ?_, h3, h4⟩
  rw [h2, Equiv.verify_eq bytecode pub bytes hbc]
  rfl

end

end NativeRustcVmArm.VmVerifier
