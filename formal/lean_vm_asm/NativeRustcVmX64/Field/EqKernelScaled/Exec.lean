module

public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Code.Vm.FieldEqKernelScaled
public import NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public import NativeRustcVmX64.Code.Vm.ScaledMul.Names
public meta import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Code.Vm.FieldEqKernelScaled

/-!
# `eq_kernel_scaled`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the frame (`Field.frameS 96`, `Field.midS 96`): the call's return-address slot at
0, the size at 16 (`[rsp + 8]`), `out`'s second word at 24 (`[rsp + 16]`, first `out`), `point`'s
end at 32, `|out|` at 40, the six pushes at 48-95, the return address at 96.
- `k0`: the entry, calling `eq_kernel` (`b0`);
- `k1`, `k2`: its result's test and the size's (`b1`, `b2`); `k3`: `None` (`b3`);
- `kE`: the epilogue (`b4`); `k5`, `k6`: the plain kernel's end and the loop's set-up;
- `k9`: a coordinate's `Scaled::fill` (region 1 the coordinate at RBP);
- `k10`-`k12`: the round's pair count; `k13`: a pair's `Scaled::mul` (region 1 `out[j]`,
  R13 eight above); `k14`: the pair's stores (region 2 `out[2^i + j]`, R13 + R12 eight above);
- `k8`: a round's end; `k16`, `k17`, `k18`: the returns' values.
-/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

/-- At a pair's stores: region 1 `out[j]`, region 2 `out[2^i + j]`. -/
def pairS : SState := init [104, 16, 16] [(.rsp, .ptr 0 8)] [] []
  [(.reg .r13, 1, 8), (.bin .add .W64 (.reg .r13) (.reg .r12), 2, 8)]

/-- `min |point| 8`. -/
def plainS : Sym := .ite (.cmp .ult .W64 (.reg .rsi) (.lit 8)) (.reg .rsi) (.lit 8)

/-- The pair count. -/
def cntS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.reg .r14)) (.reg .r14))) (.reg .r14)
    (.bin .sub .W64 (.reg .r12) (.reg .r14))

end

set_option Elab.async false

sym_part k0 := exec b0 (frameS 96)
sym_part k1 := exec b1 (midS 96)
sym_part k2 := exec b2 k1.out
sym_part k3 := exec b3 (midS 96)
sym_part kE := exec b4 (midS 96)
sym_part k5 := exec b5 (midS 96)
sym_part k6 := exec b6 k5.out
sym_part k8 := exec b8 (midS 96)
sym_part k9 := exec b9 (elemS 96 (.reg .rbp) 0)
sym_part k10 := exec b10 (midS 96)
sym_part k11 := exec b11 k10.out
sym_part k12 := exec b12 k11.out
sym_part k13 := exec b13 (elemS 96 (.reg .r13) 8)
sym_part k14 := exec b14 pairS
sym_part k15 := exec b15 (midS 96)
sym_part k16 := exec b16 (midS 96)
sym_part k17 := exec b17 (midS 96)
sym_part k18 := exec b18 (midS 96)

public theorem exits :
    k0.exit = .call NativeRustcVmX64.Vm.EqKernel.entryLabel ∧
    k1.exit = .cond (.not (.cmp .eq .W64 (.reg .rax) (.lit 1))) label_1 ∧
    k2.exit = .cond (.not (.cmp .ult .W64 (.reg .r12)
      (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r13))))) label_3 ∧
    k3.exit = .fall ∧ kE.exit = .ret (.load 0 96 8) ∧
    k5.exit = .cond (.cmp .ult .W64 (.reg .r13) (.lit 9)) label_13 ∧ k6.exit = .jump label_5 ∧
    k8.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rbp)) (.load 0 32 8)) label_11 ∧
    k9.exit = .call NativeRustcVmX64.Vm.ScaledFill.entryLabel ∧
    k10.exit = .cond (.cmp .ult .W64 (.reg .r12) (.reg .r14)) label_6 ∧
    k11.exit = .cond (.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)) label_10 ∧
    k12.exit = .fall ∧ k13.exit = .call NativeRustcVmX64.Vm.ScaledMul.entryLabel ∧
    k14.exit = .cond (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))) label_9 ∧
    k15.exit = .jump label_10 ∧ k16.exit = .jump label_12 ∧ k17.exit = .fall ∧
    k18.exit = .jump label_13 := by
  decide +kernel

public theorem k0_facts :
    (∀ p ∈ EqKernelScaled.slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) k0.out.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ k0.out.mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ i < 8, findWrite 0 (24 + i) k0.out.mem = some (.reg .rdx, i)) ∧
    k0.out.reg .rsp = some (.ptr 0 0) ∧ k0.out.reg .rdi = some (.reg .rdi) ∧
    k0.out.reg .rsi = some plainS ∧ k0.out.reg .rdx = some (.reg .rdx) ∧
    k0.out.reg .rcx = some (.reg .rcx) := by
  decide +kernel

public theorem k0_regs :
    k0.out.reg .rbx = some (.reg .r8) ∧ k0.out.reg .r12 = some (.reg .rcx) ∧
    k0.out.reg .r13 = some (.reg .rsi) ∧ k0.out.reg .r15 = some (.reg .rdi) ∧
    k0.out.reg .rbp = some plainS := by
  decide +kernel

public theorem k12_facts :
    k2.out.mem = [] ∧ k2.out.reg .rsp = some (.ptr 0 8) ∧ k2.out.reg .r14 = some (.reg .rdx) ∧
    k2.out.reg .rax = some (.lit 1) ∧
    k2.out.reg .rdx = some (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r13))) ∧
    keepsRegs (midS 96) k2.out [.rbx, .r12, .r13, .r15, .rbp] = true := by
  decide +kernel

public theorem k3_facts : k3.out.mem = [] ∧ k3.out.reg .rsp = some (.ptr 0 8) ∧
    k3.out.reg .rax = some (.lit 0) := by
  decide +kernel

public theorem kE_facts : Arrays.restores EqKernelScaled.slots 96 kE.out = true ∧ kE.out.mem = [] ∧
    kE.out.reg .rax = some (.reg .rax) ∧ kE.out.reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem k6_facts :
    (∀ w ∈ k6.out.mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    k6.out.reg .rsp = some (.ptr 0 8) ∧
    k6.out.reg .rbp = some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .rbp) (.lit 4))) ∧
    k6.out.reg .r13 = some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .r13) (.lit 4))) ∧
    (∀ i < 8, findWrite 0 (16 + i) k6.out.mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) k6.out.mem = some (.bin .add .W64 (.lit 8) (.load 0 24 8), i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) k6.out.mem =
      some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .r13) (.lit 4)), i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) k6.out.mem = some (.reg .r12, i)) ∧
    keepsRegs (midS 96) k6.out [.rbx, .rdx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem k8_facts : k8.out.mem = [] ∧ k8.out.reg .rsp = some (.ptr 0 8) ∧
    k8.out.reg .rbp = some (.bin .add .W64 (.lit 16) (.reg .rbp)) ∧
    k8.out.reg .r12 = some (.load 0 40 8) ∧ k8.out.reg .r13 = some (.load 0 32 8) ∧
    k8.out.reg .r14 = some (.bin .add .W64 (.reg .r14) (.reg .r14)) ∧
    keepsRegs (midS 96) k8.out [.rbx] = true := by
  decide +kernel

public theorem k9_facts : (∀ w ∈ k9.out.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    k9.out.reg .rsp = some (.ptr 0 0) ∧ k9.out.reg .rdi = some (.reg .rbx) ∧
    k9.out.reg .rsi = some (.load 1 0 8) ∧ k9.out.reg .rdx = some (.load 1 8 8) ∧
    keepsRegs (elemS 96 (.reg .rbp) 0) k9.out [.rbx, .rbp, .r12, .r13, .r14] = true := by
  decide +kernel

public theorem k12_out : k12.out.mem = [] ∧ k12.out.reg .rsp = some (.ptr 0 8) ∧
    k12.out.reg .r15 = some cntS ∧ k12.out.reg .r12 = some (.bin .shl .W64 (.reg .r14) (.lit 4)) ∧
    k12.out.reg .r13 = some (.load 0 24 8) ∧ k10.out.mem = [] ∧ k11.out.mem = [] ∧
    k10.out.reg .rsp = some (.ptr 0 8) ∧ k11.out.reg .rsp = some (.ptr 0 8) ∧
    keepsRegs (midS 96) k12.out [.rbx, .rbp, .r14] = true := by
  decide +kernel

public theorem k13_facts : (∀ w ∈ k13.out.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    k13.out.reg .rsp = some (.ptr 0 0) ∧ k13.out.reg .rdi = some (.reg .rbx) ∧
    k13.out.reg .rsi = some (.load 1 0 8) ∧ k13.out.reg .rdx = some (.load 1 8 8) ∧
    keepsRegs (elemS 96 (.reg .r13) 8) k13.out [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem k14_facts :
    (∀ w ∈ k14.out.mem, (w.r = 1 ∧ w.off + w.n ≤ 16) ∨ (w.r = 2 ∧ w.off + w.n ≤ 16)) ∧
    k14.out.reg .rsp = some (.ptr 0 8) ∧
    k14.out.reg .r13 = some (.bin .add .W64 (.lit 16) (.reg .r13)) ∧
    k14.out.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    (∀ i < 8, findWrite 1 (0 + i) k14.out.mem =
      some (.bin .xor .W64 (.load 1 0 8) (.reg .rax), i)) ∧
    (∀ i < 8, findWrite 1 (0 + 8 + i) k14.out.mem =
      some (.bin .xor .W64 (.load 1 8 8) (.reg .rdx), i)) ∧
    (∀ i < 8, findWrite 2 (0 + i) k14.out.mem = some (.reg .rax, i)) ∧
    (∀ i < 8, findWrite 2 (0 + 8 + i) k14.out.mem = some (.reg .rdx, i)) ∧
    keepsRegs pairS k14.out [.rbx, .rbp, .r12, .r14] = true := by
  decide +kernel

public theorem kret_facts : k15.out.mem = [] ∧ k15.out.reg .rsp = some (.ptr 0 8) ∧
    k16.out.mem = [] ∧ k16.out.reg .rsp = some (.ptr 0 8) ∧ k16.out.reg .rax = some (.lit 0) ∧
    k17.out.mem = [] ∧ k17.out.reg .rsp = some (.ptr 0 8) ∧ k17.out.reg .rax = some (.lit 1) ∧
    k18.out.mem = [] ∧ k18.out.reg .rsp = some (.ptr 0 8) ∧ k18.out.reg .rax = some (.reg .rax) ∧
    k18.out.reg .rdx = some (.load 0 16 8) ∧ k1.out.mem = [] ∧ k5.out.mem = [] ∧
    k15.out = midS 96 ∧ keepsRegs (midS 96) k1.out allRegs = true ∧
    keepsRegs (midS 96) k5.out allRegs = true := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ EqKernelScaled.slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by decide

public theorem freeRegs_slots : Arrays.freeRegs EqKernelScaled.slots = [] := by decide

end NativeRustcVmX64.Field.EqKernelScaled
