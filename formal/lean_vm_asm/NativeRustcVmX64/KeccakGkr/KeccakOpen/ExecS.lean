module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.KeccakOpen.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): the inner loops' stores
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e10 := exec b10 (stS .r15 .r13 8)
sym_block e18 := exec b18 (stS .r15 .r13 8)
sym_block e25 := exec b25 (stS .rbp .r15 8)
sym_block e30 := exec b30 (stS .rbp .r15 8)
sym_block e35 := exec b35 (stS .rbp .r15 0)
sym_block e40 := exec b40 (stS .rbp .r15 0)
sym_block e45 := exec b45 (stS .rbp .r15 0)
sym_block e50 := exec b50 (stS .rbp .r15 8)
sym_block e55 := exec b55 (stS .rbp .r15 8)
sym_block e60 := exec b60 (stS .rbp .r15 0)
sym_block e66 := exec b66 (stS .rbp .r15 8)
sym_block e71 := exec b71 (stS .rbp .r15 8)
sym_block e76 := exec b76 (stS .rbp .r15 0)
sym_block e81 := exec b81 (stS .rbp .r15 0)
sym_block e87 := exec b87 (stS .rbp .r15 8)
sym_block e92 := exec b92 (stS .rbp .r15 8)
sym_block e98 := exec b98 (stS .rbp .r15 0)

public section

theorem f10 : sOk .rbx .rbp .r13 (.bin .add .W64 (.lit 16) (.reg .r13)) [.r12, .r15, .r14] (after b10 (stS .r15 .r13 8)) = true := by
  rw [after_eq e10]; decide +kernel

theorem x10 : exec b10 (stS .r15 .r13 8) = some (after b10 (stS .r15 .r13 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r13)) 1032) NativeRustcVmX64.Vm.KeccakOpen.label_42) :=
  e10.trans (by rw [after_eq e10]; rfl)

theorem f18 : sOk .rbp .rbx .r13 (.bin .add .W64 (.lit 16) (.reg .r13)) [.r12, .r15, .r14] (after b18 (stS .r15 .r13 8)) = true := by
  rw [after_eq e18]; decide +kernel

theorem x18 : exec b18 (stS .r15 .r13 8) = some (after b18 (stS .r15 .r13 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r13)) 1032) NativeRustcVmX64.Vm.KeccakOpen.label_6) :=
  e18.trans (by rw [after_eq e18]; rfl)

theorem f25 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b25 (stS .rbp .r15 8)) = true := by
  rw [after_eq e25]; decide +kernel

theorem x25 : exec b25 (stS .rbp .r15 8) = some (after b25 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 1032) NativeRustcVmX64.Vm.KeccakOpen.label_9) :=
  e25.trans (by rw [after_eq e25]; rfl)

theorem f30 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b30 (stS .rbp .r15 8)) = true := by
  rw [after_eq e30]; decide +kernel

theorem x30 : exec b30 (stS .rbp .r15 8) = some (after b30 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 2056) NativeRustcVmX64.Vm.KeccakOpen.label_11) :=
  e30.trans (by rw [after_eq e30]; rfl)

theorem f35 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b35 (stS .rbp .r15 0)) = true := by
  rw [after_eq e35]; decide +kernel

theorem x35 : exec b35 (stS .rbp .r15 0) = some (after b35 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 3072) NativeRustcVmX64.Vm.KeccakOpen.label_13) :=
  e35.trans (by rw [after_eq e35]; rfl)

theorem f40 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b40 (stS .rbp .r15 0)) = true := by
  rw [after_eq e40]; decide +kernel

theorem x40 : exec b40 (stS .rbp .r15 0) = some (after b40 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 4096) NativeRustcVmX64.Vm.KeccakOpen.label_15) :=
  e40.trans (by rw [after_eq e40]; rfl)

theorem f45 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b45 (stS .rbp .r15 0)) = true := by
  rw [after_eq e45]; decide +kernel

theorem x45 : exec b45 (stS .rbp .r15 0) = some (after b45 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 5120) NativeRustcVmX64.Vm.KeccakOpen.label_17) :=
  e45.trans (by rw [after_eq e45]; rfl)

theorem f50 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b50 (stS .rbp .r15 8)) = true := by
  rw [after_eq e50]; decide +kernel

theorem x50 : exec b50 (stS .rbp .r15 8) = some (after b50 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 6152) NativeRustcVmX64.Vm.KeccakOpen.label_19) :=
  e50.trans (by rw [after_eq e50]; rfl)

theorem f55 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b55 (stS .rbp .r15 8)) = true := by
  rw [after_eq e55]; decide +kernel

theorem x55 : exec b55 (stS .rbp .r15 8) = some (after b55 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 7176) NativeRustcVmX64.Vm.KeccakOpen.label_21) :=
  e55.trans (by rw [after_eq e55]; rfl)

theorem f60 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b60 (stS .rbp .r15 0)) = true := by
  rw [after_eq e60]; decide +kernel

theorem x60 : exec b60 (stS .rbp .r15 0) = some (after b60 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 8192) NativeRustcVmX64.Vm.KeccakOpen.label_23) :=
  e60.trans (by rw [after_eq e60]; rfl)

theorem f66 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b66 (stS .rbp .r15 8)) = true := by
  rw [after_eq e66]; decide +kernel

theorem x66 : exec b66 (stS .rbp .r15 8) = some (after b66 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 1032) NativeRustcVmX64.Vm.KeccakOpen.label_25) :=
  e66.trans (by rw [after_eq e66]; rfl)

theorem f71 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b71 (stS .rbp .r15 8)) = true := by
  rw [after_eq e71]; decide +kernel

theorem x71 : exec b71 (stS .rbp .r15 8) = some (after b71 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 2056) NativeRustcVmX64.Vm.KeccakOpen.label_27) :=
  e71.trans (by rw [after_eq e71]; rfl)

theorem f76 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b76 (stS .rbp .r15 0)) = true := by
  rw [after_eq e76]; decide +kernel

theorem x76 : exec b76 (stS .rbp .r15 0) = some (after b76 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 3072) NativeRustcVmX64.Vm.KeccakOpen.label_29) :=
  e76.trans (by rw [after_eq e76]; rfl)

theorem f81 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b81 (stS .rbp .r15 0)) = true := by
  rw [after_eq e81]; decide +kernel

theorem x81 : exec b81 (stS .rbp .r15 0) = some (after b81 (stS .rbp .r15 0), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 4096) NativeRustcVmX64.Vm.KeccakOpen.label_31) :=
  e81.trans (by rw [after_eq e81]; rfl)

theorem f87 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b87 (stS .rbp .r15 8)) = true := by
  rw [after_eq e87]; decide +kernel

theorem x87 : exec b87 (stS .rbp .r15 8) = some (after b87 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 1032) NativeRustcVmX64.Vm.KeccakOpen.label_33) :=
  e87.trans (by rw [after_eq e87]; rfl)

theorem f92 : sOk .rbx .r12 .r15 (.bin .add .W64 (.lit 16) (.reg .r15)) [.rbp, .r14, .r13] (after b92 (stS .rbp .r15 8)) = true := by
  rw [after_eq e92]; decide +kernel

theorem x92 : exec b92 (stS .rbp .r15 8) = some (after b92 (stS .rbp .r15 8), .cond (notEnd (.bin .add .W64 (.lit 16) (.reg .r15)) 2056) NativeRustcVmX64.Vm.KeccakOpen.label_35) :=
  e92.trans (by rw [after_eq e92]; rfl)

theorem f98 : sOk .r12 .r13 .r15 (.reg .rbx) [.rbp, .r14] (after b98 (stS .rbp .r15 0)) = true := by
  rw [after_eq e98]; decide +kernel

theorem x98 : exec b98 (stS .rbp .r15 0) = some (after b98 (stS .rbp .r15 0), .cond (notEnd (.reg .rbx) 1024) NativeRustcVmX64.Vm.KeccakOpen.label_37) :=
  e98.trans (by rw [after_eq e98]; rfl)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
