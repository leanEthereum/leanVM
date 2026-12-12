module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import NativeRustcVmX64.Code.Vm.EqEval.Names
public import NativeRustcVmX64.Code.Vm.Dot.Names
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen

@[expose] public section

/-- The arithmetic tail's frame. Only the first block reads the claim directly. -/
def checkS : SState := init [280] [(.rsp, .ptr 0 8)]
def claimS : SState := init [280, 768] [(.rsp, .ptr 0 8)] [] [] [(.load 0 104 8, 1, 0)]

def muLt : SBool := .cmp .ult .W64 (.load 1 16 8) (.lit 17)

def checkCond : SBool := .cmp .eq .W64
  (.bin .or .W64 (.bin .xor .W64 (.bin .xor .W64 (.reg .rdx) (.reg .r13)) (.load 0 24 8))
    (.bin .xor .W64 (.bin .xor .W64 (.reg .rax) (.reg .rbp)) (.reg .r14))) (.lit 0)

def CheckWrites (lo : Nat) (S : SState) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ lo

instance (lo : Nat) (S : SState) : Decidable (CheckWrites lo S) := by
  unfold CheckWrites; infer_instance

def CheckRegs (rs : List Reg64) (S : SState) : Prop :=
  ∀ r ∈ rs, S.reg r = some (.reg r)

instance (rs : List Reg64) (S : SState) : Decidable (CheckRegs rs S) := by
  unfold CheckRegs; infer_instance

end

sym_block check_run36 := exec b36 claimS
sym_block check_run37 := exec b37 checkS
sym_block check_run38 := exec b38 checkS
sym_block check_run39 := exec b39 checkS
sym_block check_run40 := exec b40 checkS
sym_block check_run41 := exec b41 checkS
sym_block check_run42 := exec b42 checkS
sym_block check_run43 := exec b43 checkS
sym_block check_run44 := exec b44 checkS
sym_block check_run45 := exec b45 checkS

public section

theorem check_exit36 : exec b36 claimS = some (after b36 claimS,
    .call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) :=
  check_run36.trans (by rw [after_eq check_run36])

theorem check_ok36 : MidOk F 0 slots (after b36 claimS) = true ∧
    CheckWrites 8 (after b36 claimS) ∧
    (after b36 claimS).reg .rdi = some (.ite muLt (.load 1 16 8) (.lit 0)) ∧
    (after b36 claimS).reg .rsi = some (.ite muLt (.bin .add .W64 (.lit 24) (.load 0 104 8)) (.lit 8)) ∧
    (after b36 claimS).reg .rdx = some (.ite muLt (.load 1 16 8) (.lit 0)) ∧
    (after b36 claimS).reg .rcx = some (.load 0 40 8) ∧
    (after b36 claimS).reg .r8 = some (.lit 4) ∧
    (after b36 claimS).reg .rbx = some (.load 0 40 8) ∧
    CheckRegs [.rbp, .r12, .r13, .r14, .r15] (after b36 claimS) := by decide +kernel

theorem check_exit37 : exec b37 checkS = some (after b37 checkS,
    .call NativeRustcVmX64.Vm.EqEval.entryLabel) :=
  check_run37.trans (by rw [after_eq check_run37])

theorem check_ok37 : MidOk F 0 slots (after b37 checkS) = true ∧
    CheckWrites 32 (after b37 checkS) ∧
    (after b37 checkS).reg .rdi = some (.load 0 80 8) ∧
    (after b37 checkS).reg .rsi = some (.load 0 56 8) ∧
    (after b37 checkS).reg .rdx = some (.load 0 72 8) ∧
    (after b37 checkS).reg .rcx = some (.load 0 56 8) ∧
    (after b37 checkS).reg .r14 = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r15] (after b37 checkS) := by decide +kernel

theorem check_exit38 : exec b38 checkS = some (after b38 checkS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  check_run38.trans (by rw [after_eq check_run38])

theorem check_ok38 : MidOk F 0 slots (after b38 checkS) = true ∧
    CheckWrites 8 (after b38 checkS) ∧
    (after b38 checkS).reg .rdi = some (.load 0 24 8) ∧
    (after b38 checkS).reg .rsi = some (.reg .r14) ∧
    (after b38 checkS).reg .rdx = some (.reg .rax) ∧
    (after b38 checkS).reg .rcx = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r14, .r15] (after b38 checkS) := by decide +kernel

theorem check_exit39 : exec b39 checkS = some (after b39 checkS,
    .call NativeRustcVmX64.Vm.EqEval.entryLabel) :=
  check_run39.trans (by rw [after_eq check_run39])

theorem check_ok39 : MidOk F 0 slots (after b39 checkS) = true ∧
    CheckWrites 32 (after b39 checkS) ∧
    (after b39 checkS).reg .rdi = some (.reg .r12) ∧
    (after b39 checkS).reg .rsi = some (.reg .r15) ∧
    (after b39 checkS).reg .rdx = some (.reg .rbx) ∧
    (after b39 checkS).reg .rcx = some (.reg .r15) ∧
    (after b39 checkS).reg .r14 = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r15] (after b39 checkS) := by decide +kernel

theorem check_exit40 : exec b40 checkS = some (after b40 checkS,
    .call NativeRustcVmX64.Vm.Dot.entryLabel) :=
  check_run40.trans (by rw [after_eq check_run40])

theorem check_ok40 : MidOk F 0 slots (after b40 checkS) = true ∧
    CheckWrites 8 (after b40 checkS) ∧
    (after b40 checkS).reg .rdi = some (.load 0 120 8) ∧
    (after b40 checkS).reg .rsi = some (.lit 64) ∧
    (after b40 checkS).reg .rdx = some (.load 0 184 8) ∧
    (after b40 checkS).reg .rcx = some (.lit 64) ∧
    (after b40 checkS).reg .rbx = some (.load 0 184 8) ∧
    (after b40 checkS).reg .r15 = some (.reg .rax) ∧
    (after b40 checkS).reg .r12 = some (.reg .rdx) ∧
    CheckRegs [.rbp, .r13, .r14] (after b40 checkS) := by decide +kernel

theorem check_exit41 : exec b41 checkS = some (after b41 checkS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  check_run41.trans (by rw [after_eq check_run41])

theorem check_ok41 : MidOk F 0 slots (after b41 checkS) = true ∧
    CheckWrites 8 (after b41 checkS) ∧
    (after b41 checkS).reg .rdi = some (.load 0 24 8) ∧
    (after b41 checkS).reg .rsi = some (.reg .r14) ∧
    (after b41 checkS).reg .rdx = some (.reg .rax) ∧
    (after b41 checkS).reg .rcx = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r14, .r15] (after b41 checkS) := by decide +kernel

theorem check_exit42 : exec b42 checkS = some (after b42 checkS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  check_run42.trans (by rw [after_eq check_run42])

theorem check_ok42 : MidOk F 0 slots (after b42 checkS) = true ∧
    CheckWrites 32 (after b42 checkS) ∧
    (after b42 checkS).reg .rdi = some (.reg .r15) ∧
    (after b42 checkS).reg .rsi = some (.reg .r12) ∧
    (after b42 checkS).reg .rdx = some (.load 0 96 8) ∧
    (after b42 checkS).reg .rcx = some (.load 0 88 8) ∧
    (after b42 checkS).reg .r14 = some (.reg .rax) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r15] (after b42 checkS) := by decide +kernel

theorem check_exit43 : exec b43 checkS = some (after b43 checkS,
    .call NativeRustcVmX64.Vm.Dot.entryLabel) :=
  check_run43.trans (by rw [after_eq check_run43])

theorem check_ok43 : MidOk F 0 slots (after b43 checkS) = true ∧
    CheckWrites 8 (after b43 checkS) ∧
    (after b43 checkS).reg .rdi = some (.load 0 48 8) ∧
    (after b43 checkS).reg .rsi = some (.lit 64) ∧
    (after b43 checkS).reg .rdx = some (.reg .rbx) ∧
    (after b43 checkS).reg .rcx = some (.lit 64) ∧
    (after b43 checkS).reg .r15 = some (.reg .rax) ∧
    (after b43 checkS).reg .r12 = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r13, .r14] (after b43 checkS) := by decide +kernel

theorem check_exit44 : exec b44 checkS = some (after b44 checkS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  check_run44.trans (by rw [after_eq check_run44])

theorem check_ok44 : MidOk F 0 slots (after b44 checkS) = true ∧
    CheckWrites 8 (after b44 checkS) ∧
    (after b44 checkS).reg .rdi = some (.reg .r15) ∧
    (after b44 checkS).reg .rsi = some (.reg .r12) ∧
    (after b44 checkS).reg .rdx = some (.reg .rax) ∧
    (after b44 checkS).reg .rcx = some (.reg .rdx) ∧
    CheckRegs [.rbx, .rbp, .r12, .r13, .r14, .r15] (after b44 checkS) := by decide +kernel

theorem check_exit45 : exec b45 checkS = some (after b45 checkS, .jump NativeRustcVmX64.Vm.KeccakOpen.label_4) :=
  check_run45.trans (by rw [after_eq check_run45])

theorem check_ok45 : MidOk F 8 slots (after b45 checkS) = true ∧
    (after b45 checkS).mem = [] ∧
    (after b45 checkS).reg .r12 = some
      (.bin .merge .W8 (.reg .r12) (.ite checkCond (.lit 1) (.lit 0))) := by decide +kernel

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
