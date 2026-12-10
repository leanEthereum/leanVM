module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): round 2, the rows' copies
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e21 := exec b21 (pS kS)
sym_block e22 := exec b22 (pS (kCopy kS))
sym_block e23 := exec b23 (pS (kCopy K2))
sym_block e26 := exec b26 (pS K2)
sym_block e27 := exec b27 (pS (kCopy K2))
sym_block e28 := exec b28 (pS (kCopy K2))
sym_block e31 := exec b31 (pS K2)
sym_block e32 := exec b32 (pS (kCopy K2))
sym_block e33 := exec b33 (pS (kCopy K2))
sym_block e36 := exec b36 (pS K2)
sym_block e37 := exec b37 (pS (kCopy K2))
sym_block e38 := exec b38 (pS (kCopy K2))
sym_block e41 := exec b41 (pS K2)
sym_block e42 := exec b42 (pS (kCopy K2))
sym_block e43 := exec b43 (pS (kCopy K2))
sym_block e46 := exec b46 (pS K2)
sym_block e47 := exec b47 (pS (kCopy K2))
sym_block e48 := exec b48 (pS (kCopy K2))
sym_block e51 := exec b51 (pS K2)
sym_block e52 := exec b52 (pS (kCopy K2))
sym_block e53 := exec b53 (pS (kCopy K2))
sym_block e56 := exec b56 (pS K2)
sym_block e57 := exec b57 (pS (kCopy K2))
sym_block e58 := exec b58 (pS (kCopy K2))

public section

theorem f21 : mOk 112 P 2 [] (after b21 (pS kS)) (kCopy kS) [] = true := by
  rw [after_eq e21]; decide +kernel

theorem x21 : exec b21 (pS kS) = some (after b21 (pS kS), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e21.trans (by rw [after_eq e21])

theorem f22 : mOk 1136 (p2 1024) 2 [] (after b22 (pS (kCopy kS))) (kCopy K2) [] = true := by
  rw [after_eq e22]; decide +kernel

theorem x22 : exec b22 (pS (kCopy kS)) = some (after b22 (pS (kCopy kS)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e22.trans (by rw [after_eq e22])

theorem f23 : blkOk 24 2 [] (after b23 (pS (kCopy K2))) (kc K2 .r15 8) [] = true := by
  rw [after_eq e23]; decide +kernel

theorem x23 : exec b23 (pS (kCopy K2)) = some (after b23 (pS (kCopy K2)), .fall) :=
  e23.trans (by rw [after_eq e23])

theorem f26 : mOk 112 (p2 2048) 2 [] (after b26 (pS K2)) (kCopy K2) w26 = true := by
  rw [after_eq e26]; decide +kernel

theorem x26 : exec b26 (pS K2) = some (after b26 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e26.trans (by rw [after_eq e26])

theorem f27 : mOk 1136 (p2 3072) 2 w26 (after b27 (pS (kCopy K2))) (kCopy K2) w27 = true := by
  rw [after_eq e27]; decide +kernel

theorem x27 : exec b27 (pS (kCopy K2)) = some (after b27 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e27.trans (by rw [after_eq e27])

theorem f28 : blkOk 24 2 w27 (after b28 (pS (kCopy K2))) (kc K2 .r15 1032) w27 = true := by
  rw [after_eq e28]; decide +kernel

theorem x28 : exec b28 (pS (kCopy K2)) = some (after b28 (pS (kCopy K2)), .fall) :=
  e28.trans (by rw [after_eq e28])

theorem f31 : mOk 112 (p2 4096) 2 w27 (after b31 (pS K2)) (kCopy K2) w31 = true := by
  rw [after_eq e31]; decide +kernel

theorem x31 : exec b31 (pS K2) = some (after b31 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e31.trans (by rw [after_eq e31])

theorem f32 : mOk 1136 (p2 5120) 2 w31 (after b32 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e32]; decide +kernel

theorem x32 : exec b32 (pS (kCopy K2)) = some (after b32 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e32.trans (by rw [after_eq e32])

theorem f33 : blkOk 24 2 W4 (after b33 (pS (kCopy K2))) (kc K2 .r15 2048) W4 = true := by
  rw [after_eq e33]; decide +kernel

theorem x33 : exec b33 (pS (kCopy K2)) = some (after b33 (pS (kCopy K2)), .fall) :=
  e33.trans (by rw [after_eq e33])

theorem f36 : mOk 112 (p2 6144) 2 W4 (after b36 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e36]; decide +kernel

theorem x36 : exec b36 (pS K2) = some (after b36 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e36.trans (by rw [after_eq e36])

theorem f37 : mOk 1136 (p2 7168) 2 W4 (after b37 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e37]; decide +kernel

theorem x37 : exec b37 (pS (kCopy K2)) = some (after b37 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e37.trans (by rw [after_eq e37])

theorem f38 : blkOk 24 2 W4 (after b38 (pS (kCopy K2))) (kc K2 .r15 3072) W4 = true := by
  rw [after_eq e38]; decide +kernel

theorem x38 : exec b38 (pS (kCopy K2)) = some (after b38 (pS (kCopy K2)), .fall) :=
  e38.trans (by rw [after_eq e38])

theorem f41 : mOk 112 (p2 8192) 2 W4 (after b41 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e41]; decide +kernel

theorem x41 : exec b41 (pS K2) = some (after b41 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e41.trans (by rw [after_eq e41])

theorem f42 : mOk 1136 (p2 9216) 2 W4 (after b42 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e42]; decide +kernel

theorem x42 : exec b42 (pS (kCopy K2)) = some (after b42 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e42.trans (by rw [after_eq e42])

theorem f43 : blkOk 24 2 W4 (after b43 (pS (kCopy K2))) (kc K2 .r15 4096) W4 = true := by
  rw [after_eq e43]; decide +kernel

theorem x43 : exec b43 (pS (kCopy K2)) = some (after b43 (pS (kCopy K2)), .fall) :=
  e43.trans (by rw [after_eq e43])

theorem f46 : mOk 112 (p2 10240) 2 W4 (after b46 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e46]; decide +kernel

theorem x46 : exec b46 (pS K2) = some (after b46 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e46.trans (by rw [after_eq e46])

theorem f47 : mOk 1136 (p2 11264) 2 W4 (after b47 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e47]; decide +kernel

theorem x47 : exec b47 (pS (kCopy K2)) = some (after b47 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e47.trans (by rw [after_eq e47])

theorem f48 : blkOk 24 2 W4 (after b48 (pS (kCopy K2))) (kc K2 .r15 5128) W4 = true := by
  rw [after_eq e48]; decide +kernel

theorem x48 : exec b48 (pS (kCopy K2)) = some (after b48 (pS (kCopy K2)), .fall) :=
  e48.trans (by rw [after_eq e48])

theorem f51 : mOk 112 (p2 12288) 2 W4 (after b51 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e51]; decide +kernel

theorem x51 : exec b51 (pS K2) = some (after b51 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e51.trans (by rw [after_eq e51])

theorem f52 : mOk 1136 (p2 13312) 2 W4 (after b52 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e52]; decide +kernel

theorem x52 : exec b52 (pS (kCopy K2)) = some (after b52 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e52.trans (by rw [after_eq e52])

theorem f53 : blkOk 24 2 W4 (after b53 (pS (kCopy K2))) (kc K2 .r15 6152) W4 = true := by
  rw [after_eq e53]; decide +kernel

theorem x53 : exec b53 (pS (kCopy K2)) = some (after b53 (pS (kCopy K2)), .fall) :=
  e53.trans (by rw [after_eq e53])

theorem f56 : mOk 112 (p2 14336) 2 W4 (after b56 (pS K2)) (kCopy K2) W4 = true := by
  rw [after_eq e56]; decide +kernel

theorem x56 : exec b56 (pS K2) = some (after b56 (pS K2), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e56.trans (by rw [after_eq e56])

theorem f57 : mOk 1136 (p2 15360) 2 W4 (after b57 (pS (kCopy K2))) (kCopy K2) W4 = true := by
  rw [after_eq e57]; decide +kernel

theorem x57 : exec b57 (pS (kCopy K2)) = some (after b57 (pS (kCopy K2)), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e57.trans (by rw [after_eq e57])

theorem f58 : blkOk 24 2 W4 (after b58 (pS (kCopy K2))) (kc K2 .r15 7168) W4 = true := by
  rw [after_eq e58]; decide +kernel

theorem x58 : exec b58 (pS (kCopy K2)) = some (after b58 (pS (kCopy K2)), .fall) :=
  e58.trans (by rw [after_eq e58])

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
