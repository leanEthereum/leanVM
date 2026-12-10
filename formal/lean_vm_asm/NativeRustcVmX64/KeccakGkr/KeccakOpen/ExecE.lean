module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.KeccakOpen.Names
public import NativeRustcVmX64.Code.Vm.SlotWeights.Names
public import NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (x86-64): the entry and the exit

`b0` the prologue and `sumcheck`'s call (its seventh argument pushed), `b1` its test, `b2` the
value saved and `slot_weights`' call (the rows and the `Scaled` pushed), `b3` its test, `b4` the
result's address saved and round 0's `Scaled::fill`; `b99` the result's value, `b100` `None`,
`b101` the tag and the epilogue.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.Transcript

set_option Elab.async false

sym_block e0 := exec b0 e0S
sym_block e1 := exec b1 p8S
sym_block e2 := exec b2 (pS [])
sym_block e3 := exec b3 p8S
sym_block e4 := exec b4 (pS kS)
sym_block e99 := exec b99 outS
sym_block e100 := exec b100 (pS [])
sym_block e101 := exec b101 resS

public section

theorem f0 : ProOk 2208 0 slots (after b0 e0S) = true ∧
    (∀ w ∈ (after b0 e0S).mem, w.r = 0 ∧ (w.off + w.n ≤ 16 ∨ 2160 ≤ w.off ∧ w.off + w.n ≤ 2208)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b0 e0S).mem = some (.lit 6, i)) ∧
    (after b0 e0S).reg .rdi = some (.ptr 0 88) ∧ (after b0 e0S).reg .rsi = some (.reg .rsi) ∧
    (after b0 e0S).reg .rdx = some (.load 3 16 8) ∧ (after b0 e0S).reg .rcx = some (.load 3 24 8) ∧
    (after b0 e0S).reg .r8 = some (.lit 3) ∧ (after b0 e0S).reg .r9 = some (.load 3 32 8) ∧
    (after b0 e0S).reg .rbx = some (.reg .rdi) ∧ (after b0 e0S).reg .rbp = some (.reg .r8) ∧
    (after b0 e0S).reg .r12 = some (.reg .rdx) ∧ (after b0 e0S).reg .r13 = some (.reg .r9) ∧
    (after b0 e0S).reg .r15 = some (.reg .rcx) := by
  rw [after_eq e0]; decide +kernel

theorem x0 : exec b0 e0S = some (after b0 e0S, .call
    NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel) :=
  e0.trans (by rw [after_eq e0])

theorem f1 : MidOk 2208 24 slots (after b1 p8S) = true ∧ (after b1 p8S).mem = [] ∧
    atoms (after b1 p8S) [.rbx, .rbp, .r12, .r13, .r15] = true := by
  rw [after_eq e1]; decide +kernel

theorem x1 : exec b1 p8S = some (after b1 p8S,
    .cond (.not (.cmp .eq .W32 (.load 0 88 4) (.lit 1))) NativeRustcVmX64.Vm.KeccakOpen.label_2) :=
  e1.trans (by rw [after_eq e1])

theorem f2 : MidOk 2208 0 slots (after b2 (pS [])) = true ∧
    (∀ w ∈ (after b2 (pS [])).mem, w.r = 0 ∧ w.off + w.n ≤ 88) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b2 (pS [])).mem = some (.load 3 40 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b2 (pS [])).mem = some (.load 3 48 8, i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) (after b2 (pS [])).mem = some (.load 0 104 8, i)) ∧
    (∀ i < 8, findWrite 0 (80 + i) (after b2 (pS [])).mem = some (.load 0 96 8, i)) ∧
    (after b2 (pS [])).reg .rdi = some (.reg .r12) ∧ (after b2 (pS [])).reg .rsi = some (.reg .r15) ∧
    (after b2 (pS [])).reg .rdx = some (.reg .rbp) ∧ (after b2 (pS [])).reg .rcx = some (.reg .r13) ∧
    (after b2 (pS [])).reg .r8 = some (.load 3 0 8) ∧ (after b2 (pS [])).reg .r9 = some (.load 3 8 8) ∧
    (after b2 (pS [])).reg .rbp = some (.load 3 40 8) ∧
    (after b2 (pS [])).reg .r14 = some (.load 3 48 8) ∧ atoms (after b2 (pS [])) [.rbx] = true := by
  rw [after_eq e2]; decide +kernel

theorem x2 : exec b2 (pS []) = some (after b2 (pS []),
    .call NativeRustcVmX64.Vm.SlotWeights.entryLabel) :=
  e2.trans (by rw [after_eq e2])

theorem f3 : MidOk 2208 24 slots (after b3 p8S) = true ∧ (after b3 p8S).mem = [] ∧
    atoms (after b3 p8S) [.rbx, .rbp, .r14] = true := by
  rw [after_eq e3]; decide +kernel

theorem x3 : exec b3 p8S = some (after b3 p8S,
    .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))
      NativeRustcVmX64.Vm.KeccakOpen.label_2) :=
  e3.trans (by rw [after_eq e3])

theorem f4 : MidOk 2208 16 slots (after b4 (pS kS)) = true ∧
    (after b4 (pS kS)).mem = [⟨0, 16, 8, .retAddr⟩, ⟨0, 64, 8, .reg .rbx⟩] ∧
    regsOk (klOf 0 []) (after b4 (pS kS)) kS = true ∧
    (after b4 (pS kS)).reg .rdi = some SC ∧ (after b4 (pS kS)).reg .rsi = some (.load 1 0 8) ∧
    (after b4 (pS kS)).reg .rdx = some (.load 1 8 8) := by
  rw [after_eq e4]; decide +kernel

theorem x4 : exec b4 (pS kS) = some (after b4 (pS kS),
    .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) :=
  e4.trans (by rw [after_eq e4])

theorem f99 : MidOk 2208 24 slots (after b99 outS) = true ∧
    (after b99 outS).mem = [⟨1, 16, 8, .load 0 72 8⟩, ⟨1, 8, 8, .load 0 80 8⟩] ∧
    (after b99 outS).reg .rbx = some (.load 0 64 8) ∧ (after b99 outS).reg .rax = some (.lit 1) := by
  rw [after_eq e99]; decide +kernel

theorem x99 : exec b99 outS = some (after b99 outS, .jump NativeRustcVmX64.Vm.KeccakOpen.label_3) :=
  e99.trans (by rw [after_eq e99])

theorem f100 : MidOk 2208 24 slots (after b100 (pS [])) = true ∧
    (after b100 (pS [])).mem = [] ∧ (after b100 (pS [])).reg .rax = some (.lit 0) ∧
    atoms (after b100 (pS [])) [.rbx] = true := by
  rw [after_eq e100]; decide +kernel

theorem x100 : exec b100 (pS []) = some (after b100 (pS []), .fall) :=
  e100.trans (by rw [after_eq e100])

theorem f101 : EpiOk 2208 slots (after b101 resS) = true ∧
    (after b101 resS).mem = [⟨1, 0, 8, .reg .rax⟩] := by
  rw [after_eq e101]; decide +kernel

theorem x101 : exec b101 resS = some (after b101 resS, .ret (.load 0 2208 8)) :=
  e101.trans (by rw [after_eq e101])

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
