module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): rounds 3 to 5, the fills and the rows' copies
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e61 := exec b61 (pS K2)
sym_block e62 := exec b62 (pS K2)
sym_block e63 := exec b63 (pS (kCopy K2))
sym_block e64 := exec b64 (pS (kCopy K2))
sym_block e67 := exec b67 (pS K2)
sym_block e68 := exec b68 (pS (kCopy K2))
sym_block e69 := exec b69 (pS (kCopy K2))
sym_block e72 := exec b72 (pS K2)
sym_block e73 := exec b73 (pS (kCopy K2))
sym_block e74 := exec b74 (pS (kCopy K2))
sym_block e77 := exec b77 (pS K2)
sym_block e78 := exec b78 (pS (kCopy K2))
sym_block e79 := exec b79 (pS (kCopy K2))
sym_block e82 := exec b82 (pS K2)
sym_block e83 := exec b83 (pS K2)
sym_block e84 := exec b84 (pS (kCopy K2))
sym_block e85 := exec b85 (pS (kCopy K2))
sym_block e88 := exec b88 (pS K2)
sym_block e89 := exec b89 (pS (kCopy K2))
sym_block e90 := exec b90 (pS (kCopy K2))
sym_block e93 := exec b93 (pS K2)
sym_block e94 := exec b94 (pS K2)
sym_block e95 := exec b95 (pS (kCopy K2))
sym_block e96 := exec b96 (pS (kCopy K2))

public section

theorem f61 : fOk 3 W4 (after b61 (pS K2)) K2 W4 = true := by
  rw [after_eq e61]; decide +kernel

theorem x61 : exec b61 (pS K2) = some (after b61 (pS K2), .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e61.trans (by rw [after_eq e61])

theorem f62 : mOk 112 P 3 W4 (after b62 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e62]; decide +kernel

theorem x62 : exec b62 (pS K2) = some (after b62 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e62.trans (by rw [after_eq e62])

theorem f63 : mOk 1136 (p2 1024) 3 W4 (after b63 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e63]; decide +kernel

theorem x63 : exec b63 (pS (kCopy K2)) = some (after b63 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e63.trans (by rw [after_eq e63])

theorem f64 : blkOk 24 3 W4 (after b64 (pS (kCopy K2))) (kc K2 .r15 8) W4 = true := by
  rw [after_eq e64]; decide +kernel

theorem x64 : exec b64 (pS (kCopy K2)) = some (after b64 (pS (kCopy K2)), .fall) :=
  e64.trans (by rw [after_eq e64])

theorem f67 : mOk 112 (p2 2048) 3 W4 (after b67 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e67]; decide +kernel

theorem x67 : exec b67 (pS K2) = some (after b67 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e67.trans (by rw [after_eq e67])

theorem f68 : mOk 1136 (p2 3072) 3 W4 (after b68 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e68]; decide +kernel

theorem x68 : exec b68 (pS (kCopy K2)) = some (after b68 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e68.trans (by rw [after_eq e68])

theorem f69 : blkOk 24 3 W4 (after b69 (pS (kCopy K2))) (kc K2 .r15 1032) W4 = true := by
  rw [after_eq e69]; decide +kernel

theorem x69 : exec b69 (pS (kCopy K2)) = some (after b69 (pS (kCopy K2)), .fall) :=
  e69.trans (by rw [after_eq e69])

theorem f72 : mOk 112 (p2 4096) 3 W4 (after b72 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e72]; decide +kernel

theorem x72 : exec b72 (pS K2) = some (after b72 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e72.trans (by rw [after_eq e72])

theorem f73 : mOk 1136 (p2 5120) 3 W4 (after b73 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e73]; decide +kernel

theorem x73 : exec b73 (pS (kCopy K2)) = some (after b73 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e73.trans (by rw [after_eq e73])

theorem f74 : blkOk 24 3 W4 (after b74 (pS (kCopy K2))) (kc K2 .r15 2048) W4 = true := by
  rw [after_eq e74]; decide +kernel

theorem x74 : exec b74 (pS (kCopy K2)) = some (after b74 (pS (kCopy K2)), .fall) :=
  e74.trans (by rw [after_eq e74])

theorem f77 : mOk 112 (p2 6144) 3 W4 (after b77 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e77]; decide +kernel

theorem x77 : exec b77 (pS K2) = some (after b77 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e77.trans (by rw [after_eq e77])

theorem f78 : mOk 1136 (p2 7168) 3 W4 (after b78 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e78]; decide +kernel

theorem x78 : exec b78 (pS (kCopy K2)) = some (after b78 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e78.trans (by rw [after_eq e78])

theorem f79 : blkOk 24 3 W4 (after b79 (pS (kCopy K2))) (kc K2 .r15 3072) W4 = true := by
  rw [after_eq e79]; decide +kernel

theorem x79 : exec b79 (pS (kCopy K2)) = some (after b79 (pS (kCopy K2)), .fall) :=
  e79.trans (by rw [after_eq e79])

theorem f82 : fOk 4 W4 (after b82 (pS K2)) K2 W4 = true := by
  rw [after_eq e82]; decide +kernel

theorem x82 : exec b82 (pS K2) = some (after b82 (pS K2), .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e82.trans (by rw [after_eq e82])

theorem f83 : mOk 112 P 4 W4 (after b83 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e83]; decide +kernel

theorem x83 : exec b83 (pS K2) = some (after b83 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e83.trans (by rw [after_eq e83])

theorem f84 : mOk 1136 (p2 1024) 4 W4 (after b84 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e84]; decide +kernel

theorem x84 : exec b84 (pS (kCopy K2)) = some (after b84 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e84.trans (by rw [after_eq e84])

theorem f85 : blkOk 24 4 W4 (after b85 (pS (kCopy K2))) (kc K2 .r15 8) W4 = true := by
  rw [after_eq e85]; decide +kernel

theorem x85 : exec b85 (pS (kCopy K2)) = some (after b85 (pS (kCopy K2)), .fall) :=
  e85.trans (by rw [after_eq e85])

theorem f88 : mOk 112 (p2 2048) 4 W4 (after b88 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e88]; decide +kernel

theorem x88 : exec b88 (pS K2) = some (after b88 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e88.trans (by rw [after_eq e88])

theorem f89 : mOk 1136 (p2 3072) 4 W4 (after b89 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e89]; decide +kernel

theorem x89 : exec b89 (pS (kCopy K2)) = some (after b89 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e89.trans (by rw [after_eq e89])

theorem f90 : blkOk 24 4 W4 (after b90 (pS (kCopy K2))) (kc K2 .r15 1032) W4 = true := by
  rw [after_eq e90]; decide +kernel

theorem x90 : exec b90 (pS (kCopy K2)) = some (after b90 (pS (kCopy K2)), .fall) :=
  e90.trans (by rw [after_eq e90])

theorem f93 : fOk 5 W4 (after b93 (pS K2)) K2 W4 = true := by
  rw [after_eq e93]; decide +kernel

theorem x93 : exec b93 (pS K2) = some (after b93 (pS K2), .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e93.trans (by rw [after_eq e93])

theorem f94 : mOk 112 P 5 W4 (after b94 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e94]; decide +kernel

theorem x94 : exec b94 (pS K2) = some (after b94 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e94.trans (by rw [after_eq e94])

theorem f95 : mOk 1136 (p2 1024) 5 W4 (after b95 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e95]; decide +kernel

theorem x95 : exec b95 (pS (kCopy K2)) = some (after b95 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e95.trans (by rw [after_eq e95])

theorem f96 : blkOk 24 5 W4 (after b96 (pS (kCopy K2))) (kc kS .r15 0) W4 = true := by
  rw [after_eq e96]; decide +kernel

theorem x96 : exec b96 (pS (kCopy K2)) = some (after b96 (pS (kCopy K2)), .fall) :=
  e96.trans (by rw [after_eq e96])

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
