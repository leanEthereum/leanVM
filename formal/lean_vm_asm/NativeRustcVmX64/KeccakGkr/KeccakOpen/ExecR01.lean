module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.KeccakOpen.Names
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): rounds 0 and 1, the rows' copies and loop tests, the fills of rounds 1 and 2
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e5 := exec b5 (pS kS)
sym_block e6 := exec b6 (pS kR)
sym_block e7 := exec b7 (pS kA)
sym_block e8 := exec b8 (pS kA)
sym_block e11 := exec b11 (pS kI)
sym_block e12 := exec b12 (pS kS)
sym_block e13 := exec b13 (pS kS)
sym_block e14 := exec b14 (pS kR)
sym_block e15 := exec b15 (pS kB)
sym_block e16 := exec b16 (pS kB)
sym_block e19 := exec b19 (pS kI)
sym_block e20 := exec b20 (pS kS)

public section

theorem f5 : blkOk 24 0 [] (after b5 (pS kS)) kZ [] = true := by
  rw [after_eq e5]; decide +kernel

theorem x5 : exec b5 (pS kS) = some (after b5 (pS kS), .fall) :=
  e5.trans (by rw [after_eq e5])

theorem f6 : mOk 112 srcA0 0 [] (after b6 (pS kR)) kA [] = true := by
  rw [after_eq e6]; decide +kernel

theorem x6 : exec b6 (pS kR) = some (after b6 (pS kR), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e6.trans (by rw [after_eq e6])

theorem f7 : mOk 1136 srcB0 0 [] (after b7 (pS kA)) kA [] = true := by
  rw [after_eq e7]; decide +kernel

theorem x7 : exec b7 (pS kA) = some (after b7 (pS kA), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e7.trans (by rw [after_eq e7])

theorem f8 : blkOk 24 0 [] (after b8 (pS kA)) (kc kI .r13 8) [] = true := by
  rw [after_eq e8]; decide +kernel

theorem x8 : exec b8 (pS kA) = some (after b8 (pS kA), .fall) :=
  e8.trans (by rw [after_eq e8])

theorem f11 : blkOk 24 0 [] (after b11 (pS kI)) kN [] = true := by
  rw [after_eq e11]; decide +kernel

theorem x11 : exec b11 (pS kI) = some (after b11 (pS kI), .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.var 2) (.lit 1)) (.lit 32))) NativeRustcVmX64.Vm.KeccakOpen.label_41) :=
  e11.trans (by rw [after_eq e11])

theorem f12 : fOk 1 [] (after b12 (pS kS)) kS [] = true := by
  rw [after_eq e12]; decide +kernel

theorem x12 : exec b12 (pS kS) = some (after b12 (pS kS), .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e12.trans (by rw [after_eq e12])

theorem f13 : blkOk 24 1 [] (after b13 (pS kS)) kZ [] = true := by
  rw [after_eq e13]; decide +kernel

theorem x13 : exec b13 (pS kS) = some (after b13 (pS kS), .fall) :=
  e13.trans (by rw [after_eq e13])

theorem f14 : mOk 112 srcA0 1 [] (after b14 (pS kR)) kB [] = true := by
  rw [after_eq e14]; decide +kernel

theorem x14 : exec b14 (pS kR) = some (after b14 (pS kR), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e14.trans (by rw [after_eq e14])

theorem f15 : mOk 1136 srcB1 1 [] (after b15 (pS kB)) kB [] = true := by
  rw [after_eq e15]; decide +kernel

theorem x15 : exec b15 (pS kB) = some (after b15 (pS kB), .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  e15.trans (by rw [after_eq e15])

theorem f16 : blkOk 24 1 [] (after b16 (pS kB)) (kc kI .r13 8) [] = true := by
  rw [after_eq e16]; decide +kernel

theorem x16 : exec b16 (pS kB) = some (after b16 (pS kB), .fall) :=
  e16.trans (by rw [after_eq e16])

theorem f19 : blkOk 24 1 [] (after b19 (pS kI)) kN [] = true := by
  rw [after_eq e19]; decide +kernel

theorem x19 : exec b19 (pS kI) = some (after b19 (pS kI), .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.var 2) (.lit 1)) (.lit 16))) NativeRustcVmX64.Vm.KeccakOpen.label_5) :=
  e19.trans (by rw [after_eq e19])

theorem f20 : fOk 2 [] (after b20 (pS kS)) kS [] = true := by
  rw [after_eq e20]; decide +kernel

theorem x20 : exec b20 (pS kS) = some (after b20 (pS kS), .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e20.trans (by rw [after_eq e20])

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
