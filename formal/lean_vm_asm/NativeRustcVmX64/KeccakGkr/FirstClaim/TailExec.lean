module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Defs
public import NativeRustcVmX64.Code.Vm.FirstClaim.Names
public import NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public import NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public meta import NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FirstClaim NativeRustcVmX64.Transcript

@[expose] public section

/-- The segment is read through the pointer kept in the frame. -/
def valueS : SState :=
  init [904, 16] [(.rsp, .ptr 0 8)] [] [] [(.load 0 32 8, 1, 0)]

/-- The first copy reads `memcpy`'s GOT entry; the second uses RBX. -/
def copyS : SState :=
  (init [904, 32, 8] [(.rsp, .ptr 0 8)] [] []
    (argAliases ++ [(.gotSlot "memcpy", 2, 0)])).withKnownBytes 2 0 8 (.label "memcpy")

def copyRetS : SState := init [904, 32] [(.rsp, .ptr 0 8), (.rbx, .label "memcpy")] [] [] argAliases

def outS : SState := init [904, 776] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

def sizeTest : SBool := .cmp .ult .W64 (.load 0 56 8) (.lit 4)
def muTest : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)
def extendTest : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

end

set_option Elab.async false

sym_block t17 := exec b17 callS
sym_block t18 := exec b18 callS
sym_block t19 := exec b19 callS
sym_block t20 := exec b20 callS
sym_block t21 := exec b21 callS
sym_block t22 := exec b22 callS
sym_block t23 := exec b23 callS
sym_block t24a := exec (b24.take 3) valueS
sym_block t24b := exec (b24.drop 3) callS
sym_block t25 := exec b25 copyS
sym_block t26 := exec b26 copyRetS
sym_block t27 := exec b27 outS
sym_block t29 := exec b29 callS

public section

theorem ok_b17 : MidOk 896 8 slots (after b17 callS) = true ∧ within (after b17 callS) 96 360 = true ∧
    (after b17 callS).reg .rbx = some (.load 0 56 8) := by
  rw [after_eq t17]; decide +kernel

theorem exit_b17 : exec b17 callS = some (after b17 callS, .cond sizeTest label_18) :=
  t17.trans (by rw [after_eq t17]; rfl)

theorem ok_b18 : MidOk 896 0 slots (after b18 callS) = true ∧ within (after b18 callS) 0 8 = true ∧
    (after b18 callS).reg .rdi = some (.load 0 40 8) ∧
    (after b18 callS).reg .rsi = some (.lit 4) ∧ (after b18 callS).reg .rdx = some (.ptr 0 104) ∧
    (after b18 callS).reg .rcx = some (.lit 16) ∧ atoms (after b18 callS) [.rbx] = true := by
  rw [after_eq t18]; decide +kernel

theorem exit_b18 : exec b18 callS = some (after b18 callS, .call NativeRustcVmX64.Vm.EqKernel.entryLabel) :=
  t18.trans (by rw [after_eq t18])

theorem ok_tailTest : ∀ b ∈ [b19, b21, b23], MidOk 896 8 slots (after b callS) = true ∧
    (after b callS).mem = [] ∧ atoms (after b callS) [.rdx, .rbx] = true := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [after_eq t19]; decide +kernel
  · rw [after_eq t21]; decide +kernel
  · rw [after_eq t23]; decide +kernel

theorem exit_b19 : exec b19 callS = some (after b19 callS, .cond muTest label_18) :=
  t19.trans (by rw [after_eq t19]; rfl)
theorem exit_b21 : exec b21 callS = some (after b21 callS, .cond extendTest label_18) :=
  t21.trans (by rw [after_eq t21]; rfl)
theorem exit_b23 : exec b23 callS = some (after b23 callS, .cond extendTest label_18) :=
  t23.trans (by rw [after_eq t23]; rfl)

theorem ok_b20 : MidOk 896 0 slots (after b20 callS) = true ∧ within (after b20 callS) 0 848 = true ∧
    (∀ w ∈ (after b20 callS).mem, w.off + w.n ≤ 8 ∨ (96 ≤ w.off ∧ w.off + w.n ≤ 104) ∨ 360 ≤ w.off) ∧
    (∀ i < 8, findWrite 0 (96 + i) (after b20 callS).mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (360 + i) (after b20 callS).mem = some (.lit 0, i)) ∧
    (after b20 callS).reg .rdi = some (.ptr 0 360) ∧
    (after b20 callS).reg .rsi = some (.bin .add .W64 (.lit 64) (.load 0 40 8)) ∧
    (after b20 callS).reg .rdx = some (.bin .add .W64 (.lit 18446744073709551612) (.reg .rbx)) := by
  rw [after_eq t20]; decide +kernel

theorem exit_b20 : exec b20 callS = some (after b20 callS, .call NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) :=
  t20.trans (by rw [after_eq t20])

theorem ok_b22 : MidOk 896 0 slots (after b22 callS) = true ∧ within (after b22 callS) 0 8 = true ∧
    (after b22 callS).reg .rdi = some (.ptr 0 360) ∧ (after b22 callS).reg .rsi = some (.load 0 32 8) ∧
    (after b22 callS).reg .rdx = some (.lit 1) := by
  rw [after_eq t22]; decide +kernel

theorem exit_b22 : exec b22 callS = some (after b22 callS, .call NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) :=
  t22.trans (by rw [after_eq t22])

theorem ok_b24a : MidOk 896 8 slots (after (b24.take 3) valueS) = true ∧
    (after (b24.take 3) valueS).mem = [] ∧
    (after (b24.take 3) valueS).reg .rdi = some (.load 1 0 8) ∧
    (after (b24.take 3) valueS).reg .rsi = some (.load 1 8 8) := by
  rw [after_eq t24a]; decide +kernel

theorem exit_b24a : exec (b24.take 3) valueS = some (after (b24.take 3) valueS, .fall) :=
  t24a.trans (by rw [after_eq t24a])

theorem ok_b24b : MidOk 896 0 slots (after (b24.drop 3) callS) = true ∧
    within (after (b24.drop 3) callS) 0 8 = true ∧
    (after (b24.drop 3) callS).reg .rdx = some (.load 0 48 8) ∧
    (after (b24.drop 3) callS).reg .rcx = some (.load 1 0 8) ∧
    atoms (after (b24.drop 3) callS) [.rdi, .rsi] = true := by
  rw [after_eq t24b]; decide +kernel

theorem exit_b24b : exec (b24.drop 3) callS =
    some (after (b24.drop 3) callS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  t24b.trans (by rw [after_eq t24b])

theorem ok_b25 : MidOk 896 0 slots (after b25 copyS) = true ∧ within (after b25 copyS) 0 8 = true ∧
    (after b25 copyS).reg .rdi = some (.bin .add .W64 (.load 0 16 8) (.lit 24)) ∧
    (after b25 copyS).reg .rsi = some (.ptr 0 96) ∧ (after b25 copyS).reg .rdx = some (.lit 264) ∧
    (after b25 copyS).reg .r14 = some (.bin .xor .W64 (.reg .rax) (.load 1 8 8)) ∧
    (after b25 copyS).reg .r15 = some (.bin .xor .W64 (.reg .rdx) (.load 1 16 8)) ∧
    (after b25 copyS).reg .r12 = some (.load 0 16 8) ∧
    (after b25 copyS).reg .rbx = some (.label "memcpy") := by
  rw [after_eq t25]; decide +kernel

theorem exit_b25 : exec b25 copyS = some (after b25 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  t25.trans (by rw [after_eq t25])

theorem ok_b26 : MidOk 896 0 slots (after b26 copyRetS) = true ∧ within (after b26 copyRetS) 0 8 = true ∧
    (after b26 copyRetS).reg .rdi = some (.bin .add .W64 (.reg .r12) (.lit 288)) ∧
    (after b26 copyRetS).reg .rsi = some (.ptr 0 360) ∧ (after b26 copyRetS).reg .rdx = some (.lit 488) ∧
    atoms (after b26 copyRetS) [.r12, .r14, .r15] = true := by
  rw [after_eq t26]; decide +kernel

theorem exit_b26 : exec b26 copyRetS = some (after b26 copyRetS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  t26.trans (by rw [after_eq t26])

theorem ok_b27 : MidOk 896 8 slots (after b27 outS) = true ∧
    (∀ w ∈ (after b27 outS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b27 outS).mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b27 outS).mem = some (.reg .r14, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b27 outS).mem = some (.reg .r15, t)) := by
  rw [after_eq t27]; decide +kernel

theorem exit_b27 : exec b27 outS = some (after b27 outS, .jump label_19) :=
  t27.trans (by rw [after_eq t27])

theorem ok_b29 : EpiOk 896 slots (after b29 callS) = true ∧ (after b29 callS).mem = [] := by
  rw [after_eq t29]; decide +kernel

theorem exit_b29 : exec b29 callS = some (after b29 callS, .ret (.load 0 896 8)) :=
  t29.trans (by rw [after_eq t29])

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
