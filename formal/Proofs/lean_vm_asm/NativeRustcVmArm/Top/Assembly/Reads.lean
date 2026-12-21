module

public import NativeRustcVmArm.Top.Assembly
public import NativeRustcVmArm.Top.ReadMemory

namespace NativeRustcVmArm.VmVerifier

open NativeRustcArm NativeVm NativeRustcVm NativeRustcVm.Top

@[expose] public section

/-- The verdict also holds with every byte outside the contract regions removed. Kraken faults on
a load from those absent bytes. -/
theorem asm_correct_reads [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
    {bytes : List UInt8} {bytecode : List UInt64} {pub : Vector UInt64 4}
    {a : NativeVm.Entry.Areas} {m : MachineData}
    (hin : NativeVm.Entry.EntryPre m.dmem m.regs.X0 a bytes (Model.prepare bytecode) pub)
    (hbc : bytecode.length < 2 ^ 64)
    (hstack : StackOk m leanvmVerifyStack) (hrod : RodataAt m leanvmVerifyStack)
    (hapS : ApartFrom (entryRegions m.regs.X0 a bytes.length (Model.prepare bytecode).length)
      (stackBelow m leanvmVerifyStack) leanvmVerifyStack)
    (hapR : ∀ r ∈ entryRegions m.regs.X0 a bytes.length (Model.prepare bytecode).length,
      0 < r.size → RodataApart r.addr r.size) :
    let confined := restrictedState m a bytes.length (Model.prepare bytecode).length
    (∀ p, ¬ NativeRustc.ReadRegions
        (readRegions m a bytes.length (Model.prepare bytecode).length) p →
      confined.dmem.get? p = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = retOf confined ∧
      st.data.regs.X0 = (if Checks a bytes.length (Model.prepare bytecode).length
        then verdictWord bytes bytecode pub else 0) ∧
      NativeRustcVm.SameOutside confined.dmem st.data.dmem
        (InAny [⟨a.work.toBitVec, workAreaBytes⟩, stackR confined leanvmVerifyStack]) ∧
      Saved confined st.data) ⟨confined, Kraken.label! Vm.LeanvmVerify.entryLabel⟩ := by
  dsimp only
  refine ⟨fun p hp ↦ NativeRustc.restrictMemory_outside m.dmem hp, ?_⟩
  obtain ⟨hi, hs, hr⟩ := restricted_pre hin hstack hrod
  exact asm_correct hP hi hbc hs hr hapS hapR

end

end NativeRustcVmArm.VmVerifier
