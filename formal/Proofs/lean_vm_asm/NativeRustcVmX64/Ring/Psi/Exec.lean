module

import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.Ring.Psi.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RingPsi
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingPsi
public meta import Elf.X64.Sym.Tactic

namespace NativeRustcVmX64.Ring.Psi

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.RingPsi

@[expose] public section

abbrev slots : Slots := [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]
abbrev entry : SState := init [104] [(.rsp, .ptr 0 96)]
abbrev sqS : SState := init [104, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
abbrev mulS : SState := init [104] [(.rsp, .ptr 0 8), (.r13, .ptr 0 16)]
abbrev retS : SState := init [104, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0)]

abbrev sqB (j : Fin 8) : List Directive := #[b1, b3, b5, b7, b9, b11, b13, b15][j]
abbrev sqOff (j : Fin 8) : Nat := #[b1Offset, b3Offset, b5Offset, b7Offset, b9Offset, b11Offset, b13Offset, b15Offset][j]
abbrev mulB (j : Fin 7) : List Directive := #[b2, b4, b6, b8, b10, b12, b14][j]
abbrev mulOff (j : Fin 7) : Nat := #[b2Offset, b4Offset, b6Offset, b8Offset, b10Offset, b12Offset, b14Offset][j]
abbrev afterSq (j : Fin 8) : Nat := #[b2Offset, b4Offset, b6Offset, b8Offset, b10Offset, b12Offset, b14Offset, b16Offset][j]

def sumReg (first : Bool) (r : Reg64) (off : Nat) : Sym :=
  if first then .load 0 off 8 else .bin .xor .W64 (.reg r) (.load 0 off 8)

structure SqCert (j : Fin 8) where
  state : SState
  place : (sqB j).IsInfixAt code (sqOff j)
  nonempty : sqB j ≠ []
  next : sqOff j + (sqB j).length = afterSq j
  run : exec (sqB j) sqS = some (state, .call NativeRustcVmX64.Vm.EWSquare.entryLabel)
  frame : MidOk 96 0 slots state = true
  writes : ∀ w ∈ state.mem, w.r = 0 ∧ w.off + w.n ≤ 40
  di : state.reg .rdi = some (.ptr 1 0)
  si : state.reg .rsi = some (.ptr 0 16)
  r14 : state.reg .r14 = some (.ptr 1 0)
  r15 : state.reg .r15 = some (.reg .r15)
  r13 : state.reg .r13 = some (.reg .r13)
  rbp : state.reg .rbp = some (sumReg (j.val == 0) .rbp 16)
  rbx : state.reg .rbx = some (sumReg (j.val == 0) .rbx 24)
  r12 : state.reg .r12 = some (sumReg (j.val == 0) .r12 32)
  copy0 : ∀ i < 8, findWrite 0 (16 + i) state.mem = some (.load 1 0 8, i)
  copy1 : ∀ i < 8, findWrite 0 (24 + i) state.mem = some (.load 1 8 8, i)
  copy2 : ∀ i < 8, findWrite 0 (32 + i) state.mem = some (.load 1 16 8, i)

structure MulCert (j : Fin 7) where
  state : SState
  place : (mulB j).IsInfixAt code (mulOff j)
  nonempty : mulB j ≠ []
  next : mulOff j + (mulB j).length = sqOff ⟨j.val + 1, by omega⟩
  run : exec (mulB j) mulS = some (state, .call NativeRustcVmX64.Vm.EWMul.entryLabel)
  frame : MidOk 96 0 slots state = true
  writes : ∀ w ∈ state.mem, w.r = 0 ∧ w.off + w.n ≤ 8
  di : state.reg .rdi = some (.ptr 0 16)
  si : state.reg .rsi = some (if j.val == 6 then .bin .add .W64 (.lit 168) (.reg .r15)
    else .bin .add .W64 (.reg .r15) (.lit (24 * (j.val + 1))))
  dx : state.reg .rdx = some (.reg .r14)
  r14 : state.reg .r14 = some (.reg .r14)
  r15 : state.reg .r15 = some (if j.val == 6 then .bin .add .W64 (.lit 168) (.reg .r15) else .reg .r15)
  r13 : state.reg .r13 = some (.ptr 0 16)
  rbp : state.reg .rbp = some (.reg .rbp)
  rbx : state.reg .rbx = some (.reg .rbx)
  r12 : state.reg .r12 = some (.reg .r12)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entry
sym_block run_b1 := exec b1 sqS
sym_block run_b2 := exec b2 mulS
sym_block run_b3 := exec b3 sqS
sym_block run_b4 := exec b4 mulS
sym_block run_b5 := exec b5 sqS
sym_block run_b6 := exec b6 mulS
sym_block run_b7 := exec b7 sqS
sym_block run_b8 := exec b8 mulS
sym_block run_b9 := exec b9 sqS
sym_block run_b10 := exec b10 mulS
sym_block run_b11 := exec b11 sqS
sym_block run_b12 := exec b12 mulS
sym_block run_b13 := exec b13 sqS
sym_block run_b14 := exec b14 mulS
sym_block run_b15 := exec b15 sqS
sym_block run_b16 := exec b16 retS

public noncomputable def squareBlocks (j : Fin 8) : SqCert j := Classical.choice (by
  fin_cases j <;> constructor
  · exact ⟨_, b1_in_code, by simp [sqB, b1], rfl, run_b1, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b3_in_code, by simp [sqB, b3], rfl, run_b3, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b5_in_code, by simp [sqB, b5], rfl, run_b5, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b7_in_code, by simp [sqB, b7], rfl, run_b7, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b9_in_code, by simp [sqB, b9], rfl, run_b9, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b11_in_code, by simp [sqB, b11], rfl, run_b11, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b13_in_code, by simp [sqB, b13], rfl, run_b13, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨_, b15_in_code, by simp [sqB, b15], rfl, run_b15, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  )

public noncomputable def multiplyBlocks (j : Fin 7) : MulCert j := Classical.choice (by
  fin_cases j <;> constructor
  · exact ⟨_, b2_in_code, by simp [mulB, b2], rfl, run_b2, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b4_in_code, by simp [mulB, b4], rfl, run_b4, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b6_in_code, by simp [mulB, b6], rfl, run_b6, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b8_in_code, by simp [mulB, b8], rfl, run_b8, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b10_in_code, by simp [mulB, b10], rfl, run_b10, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b12_in_code, by simp [mulB, b12], rfl, run_b12, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, b14_in_code, by simp [mulB, b14], rfl, run_b14, by decide +kernel, by decide +kernel,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  )

end NativeRustcVmX64.Ring.Psi
