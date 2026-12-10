module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.ScaledMul.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): the inner loops' loads
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e9 := exec b9 (loS .r13 8)
sym_block e17 := exec b17 (loS .r13 8)
sym_block e24 := exec b24 (loS .r15 8)
sym_block e29 := exec b29 (loS .r15 1032)
sym_block e34 := exec b34 (loS .r15 2048)
sym_block e39 := exec b39 (loS .r15 3072)
sym_block e44 := exec b44 (loS .r15 4096)
sym_block e49 := exec b49 (loS .r15 5128)
sym_block e54 := exec b54 (loS .r15 6152)
sym_block e59 := exec b59 (loS .r15 7168)
sym_block e65 := exec b65 (loS .r15 8)
sym_block e70 := exec b70 (loS .r15 1032)
sym_block e75 := exec b75 (loS .r15 2048)
sym_block e80 := exec b80 (loS .r15 3072)
sym_block e86 := exec b86 (loS .r15 8)
sym_block e91 := exec b91 (loS .r15 1032)
sym_block e97 := exec b97 (loS .r15 0)

public section

theorem f9 : lOk .r14 .rbx .rbp [.r13, .r12, .r15, .r14] (after b9 (loS .r13 8)) = true := by
  rw [after_eq e9]; decide +kernel

theorem x9 : exec b9 (loS .r13 8) = some (after b9 (loS .r13 8), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e9.trans (by rw [after_eq e9])

theorem f17 : lOk .r14 .rbp .rbx [.r13, .r12, .r15, .r14] (after b17 (loS .r13 8)) = true := by
  rw [after_eq e17]; decide +kernel

theorem x17 : exec b17 (loS .r13 8) = some (after b17 (loS .r13 8), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e17.trans (by rw [after_eq e17])

theorem f24 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b24 (loS .r15 8)) = true := by
  rw [after_eq e24]; decide +kernel

theorem x24 : exec b24 (loS .r15 8) = some (after b24 (loS .r15 8), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e24.trans (by rw [after_eq e24])

theorem f29 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b29 (loS .r15 1032)) = true := by
  rw [after_eq e29]; decide +kernel

theorem x29 : exec b29 (loS .r15 1032) = some (after b29 (loS .r15 1032), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e29.trans (by rw [after_eq e29])

theorem f34 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b34 (loS .r15 2048)) = true := by
  rw [after_eq e34]; decide +kernel

theorem x34 : exec b34 (loS .r15 2048) = some (after b34 (loS .r15 2048), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e34.trans (by rw [after_eq e34])

theorem f39 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b39 (loS .r15 3072)) = true := by
  rw [after_eq e39]; decide +kernel

theorem x39 : exec b39 (loS .r15 3072) = some (after b39 (loS .r15 3072), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e39.trans (by rw [after_eq e39])

theorem f44 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b44 (loS .r15 4096)) = true := by
  rw [after_eq e44]; decide +kernel

theorem x44 : exec b44 (loS .r15 4096) = some (after b44 (loS .r15 4096), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e44.trans (by rw [after_eq e44])

theorem f49 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b49 (loS .r15 5128)) = true := by
  rw [after_eq e49]; decide +kernel

theorem x49 : exec b49 (loS .r15 5128) = some (after b49 (loS .r15 5128), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e49.trans (by rw [after_eq e49])

theorem f54 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b54 (loS .r15 6152)) = true := by
  rw [after_eq e54]; decide +kernel

theorem x54 : exec b54 (loS .r15 6152) = some (after b54 (loS .r15 6152), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e54.trans (by rw [after_eq e54])

theorem f59 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b59 (loS .r15 7168)) = true := by
  rw [after_eq e59]; decide +kernel

theorem x59 : exec b59 (loS .r15 7168) = some (after b59 (loS .r15 7168), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e59.trans (by rw [after_eq e59])

theorem f65 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b65 (loS .r15 8)) = true := by
  rw [after_eq e65]; decide +kernel

theorem x65 : exec b65 (loS .r15 8) = some (after b65 (loS .r15 8), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e65.trans (by rw [after_eq e65])

theorem f70 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b70 (loS .r15 1032)) = true := by
  rw [after_eq e70]; decide +kernel

theorem x70 : exec b70 (loS .r15 1032) = some (after b70 (loS .r15 1032), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e70.trans (by rw [after_eq e70])

theorem f75 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b75 (loS .r15 2048)) = true := by
  rw [after_eq e75]; decide +kernel

theorem x75 : exec b75 (loS .r15 2048) = some (after b75 (loS .r15 2048), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e75.trans (by rw [after_eq e75])

theorem f80 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b80 (loS .r15 3072)) = true := by
  rw [after_eq e80]; decide +kernel

theorem x80 : exec b80 (loS .r15 3072) = some (after b80 (loS .r15 3072), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e80.trans (by rw [after_eq e80])

theorem f86 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b86 (loS .r15 8)) = true := by
  rw [after_eq e86]; decide +kernel

theorem x86 : exec b86 (loS .r15 8) = some (after b86 (loS .r15 8), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e86.trans (by rw [after_eq e86])

theorem f91 : lOk .r14 .rbx .r12 [.r15, .rbp, .r14, .r13] (after b91 (loS .r15 1032)) = true := by
  rw [after_eq e91]; decide +kernel

theorem x91 : exec b91 (loS .r15 1032) = some (after b91 (loS .r15 1032), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e91.trans (by rw [after_eq e91])

theorem f97 : lOk .r14 .r12 .r13 [.r15, .rbp, .r14] (after b97 (loS .r15 0)) = true ∧ (after b97 (loS .r15 0)).reg .rbx = some (.bin .add .W64 (.reg .r15) (.lit 16)) := by
  rw [after_eq e97]; decide +kernel

theorem x97 : exec b97 (loS .r15 0) = some (after b97 (loS .r15 0), .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) :=
  e97.trans (by rw [after_eq e97])

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
