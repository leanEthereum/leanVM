module

public import SphincsAsm.FileArm
public import SphincsAsm.Statement.EncArm
public import Elf.Arm.EncMachine.Sim

/-!
# The contract of AArch64 `sphincs_verify` on the machine that decodes by the A64 encoding

Proves `LoadedVerifyConfinedEnc`, `FileVerifyConfinedEnc` and `FileBytesVerifyConfinedEnc`
(`SphincsAsm.Statement.EncArm`) from the theorems on the byte machine (`loadedVerifyConfined`,
`fileVerifyConfined`) and `NativeRustcArm.EncMachine.run_of_run`: every run of the byte machine,
which decodes with `decodeArmWord`, is a run of the machine that decodes by `Encodes`, because the
decoder is sound for the encoding and a word encodes at most one instruction. Pins the axioms.
-/

public section

namespace SphincsAsm.EncArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement.BytesArm SphincsAsm.Statement.FileArm SphincsAsm.Statement.EncArm

/-- `VerifyConfinedBytesOn` gives `VerifyConfinedEncOn`: the byte machine's runs are runs of the
machine that decodes by `Encodes`. -/
theorem encOn_of_bytesOn {code : CodeMem} [NativeRustcArm.Host] (h : VerifyConfinedBytesOn code) :
    VerifyConfinedEncOn code := by
  intro pk msg sig init h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hmem, hrun⟩ := h pk msg sig init h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨hmem, EncMachine.run_of_run hrun⟩

/-- **The contract of `sphincs_verify` on the machine that decodes by the A64 encoding**:
`LoadedVerifyConfinedEnc`. -/
theorem loadedVerifyConfinedEnc : LoadedVerifyConfinedEnc := by
  intro lay hst code hload
  let _ : NativeRustcArm.Host := mkArmHost closedSpec lay hst
  obtain ⟨h1, h2, h3, h4, h5⟩ := SphincsAsm.BytesArm.loadedVerifyConfined lay hst code hload
  exact ⟨h1, h2, h3, h4, encOn_of_bytesOn h5⟩

/-- **The contract of `sphincs_verify` on a loaded file, on the machine that decodes by the A64
encoding**: `FileVerifyConfinedEnc`. -/
theorem fileVerifyConfinedEnc : FileVerifyConfinedEnc := by
  intro f lay hst hstatic hcode
  let _ : NativeRustcArm.Host := mkArmHost closedSpec lay hst
  obtain ⟨h1, h2, h3, h4, h5⟩ := SphincsAsm.FileArm.fileVerifyConfined f lay hst hstatic hcode
  exact ⟨h1, h2, h3, h4, encOn_of_bytesOn h5⟩

/-- **The contract of `sphincs_verify` on the bytes of a file, on the machine that decodes by the
A64 encoding**: `FileBytesVerifyConfinedEnc`, from `fileVerifyConfinedEnc`. -/
theorem fileBytesVerifyConfinedEnc : FileBytesVerifyConfinedEnc :=
  fun _ f lay hst _ hstatic hcode => fileVerifyConfinedEnc f lay hst hstatic hcode

end SphincsAsm.EncArm

/-- info: 'SphincsAsm.EncArm.loadedVerifyConfinedEnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.EncArm.loadedVerifyConfinedEnc

/-- info: 'SphincsAsm.EncArm.fileVerifyConfinedEnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.EncArm.fileVerifyConfinedEnc

/-- info: 'SphincsAsm.EncArm.fileBytesVerifyConfinedEnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.EncArm.fileBytesVerifyConfinedEnc
