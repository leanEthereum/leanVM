module

public import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Field.Parts
public import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled
public meta import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledMul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ScaledMul.Names

/-! Symbolic blocks of the specialization with exactly 8192 output slots. RSP is 8 into
its 112-byte frame outside of calls. The `Scaled::mul` return slot is at offset 40. -/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Arrays
  NativeRustcVmX64.Vm.FieldEqKernelScaled

@[expose] public section

/-- The pushed registers, high to low. -/
def slots : List (Nat × Reg64) :=
  [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def pairS : SState := init [120, 24, 24] [(.rsp, .ptr 0 8)] [] []
  [(.reg .r14, 1, 0), (.bin .add .W64 (.reg .r14) (.reg .r15), 2, 0)]

def plainS : Sym := .ite (.cmp .ult .W64 (.reg .rsi) (.lit 8)) (.reg .rsi) (.lit 8)

def ofsS (r : Reg64) : Sym :=
  .bin .mul .W64 (.bin .add .W64 (.reg r) (.bin .mul .W64 (.reg r) (.lit 2))) (.lit 8)

def shiftS (n : Nat) : SState := init [120] [(.rsp, .ptr 0 8), (.rbp, .lit n)]
def shifted (n : Nat) : SState × Exit := (exec b2 (shiftS n)).getD (shiftS n, .fall)

def splitS (i : Nat) : SState := init [120] [(.rsp, .ptr 0 8), (.r12, .lit (2 ^ i))]
def guarded (i : Nat) : SState × Exit := (exec b7 (splitS i)).getD (splitS i, .fall)
def counted (i : Nat) : SState × Exit := (exec b8 (guarded i).1).getD (splitS i, .fall)

def cursorS : Sym := .bin .add .W64 (.lit 24) (.load 0 32 8)
def leftS (o : Nat) : Sym := .bin .xor .W64 (.load 1 o 8) (.load 0 (40 + o) 8)

def keptLoop : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_part k0 := exec b0 (frameS 112)
sym_part k1 := exec b1 (midS 112)
sym_part k3 := exec b3 (midS 112)
sym_part k5 := exec b5 (midS 112)
sym_part k6 := exec b6 (midS 112)
sym_part k9 := exec b9 (midS 112)
sym_part k10 := exec b10 (midS 112)
sym_part k11 := exec b11 pairS
sym_part k12 := exec b12 (midS 112)
sym_part k15 := exec b15 (midS 112)
sym_part k16 := exec b16 (midS 112)

public theorem slots_ok : ∀ p ∈ slots, 64 ≤ p.1 ∧ p.1 + 8 ≤ 112 := by native_decide
public theorem freeRegs_slots : Arrays.freeRegs slots = [] := by native_decide

public theorem cert0 :
    k0.exit = .call NativeRustcVmX64.Vm.EqKernel.entryLabel ∧
    (∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) k0.out.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ k0.out.mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (∀ i < 8, findWrite 0 (16 + i) k0.out.mem = some (.reg .rdx, i)) ∧
    k0.out.reg .rsp = some (.ptr 0 0) ∧ k0.out.reg .rdi = some (.reg .rdi) ∧
    k0.out.reg .rsi = some plainS ∧ k0.out.reg .rdx = some (.reg .rdx) ∧
    k0.out.reg .rcx = some (.lit 8192) ∧ k0.out.reg .rbx = some (.reg .rcx) ∧
    k0.out.reg .rbp = some (.reg .rsi) ∧ k0.out.reg .r13 = some (.reg .rdi) ∧
    k0.out.reg .r14 = some plainS := by native_decide

public theorem cert1 :
    k1.exit = .cond (.not (.cmp .eq .W64 (.reg .rax) (.lit 1))) label_1 ∧
    k1.out.mem = [] ∧ keepsRegs (midS 112) k1.out (.rsp :: .rdx :: keptLoop) = true := by native_decide

public theorem cert2 (n : Nat) (hn : n ≤ 13) :
    exec b2 (shiftS n) = some (shifted n) ∧
    (shifted n).2 = .cond (.lit (decide (n < 9))) label_11 ∧
    (shifted n).1.mem = [] ∧ (shifted n).1.reg .rax = some (.lit 1) ∧
    (shifted n).1.reg .rdx = some (.lit (2 ^ n)) ∧
    (shifted n).1.reg .r12 = some (.reg .rdx) ∧
    keepsRegs (shiftS n) (shifted n).1 [.rsp, .rbx, .rbp, .r13, .r14] = true := by
  interval_cases n <;> native_decide

public theorem cert3 :
    k3.exit = .jump label_4 ∧
    (∀ w ∈ k3.out.mem, w.r = 0 ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 8, findWrite 0 (8 + i) k3.out.mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) k3.out.mem = some (.bin .add .W64 (.reg .r13) (ofsS .rbp), i)) ∧
    k3.out.reg .rbp = some (.ptr 0 40) ∧
    k3.out.reg .r14 = some (.bin .add .W64 (.reg .r13) (ofsS .r14)) ∧
    keepsRegs (midS 112) k3.out [.rsp, .rbx, .r12] = true := by native_decide

public theorem cert3_gap :
    ∀ w ∈ k3.out.mem, w.r = 0 ∧ (w.off + w.n ≤ 16 ∨ 24 ≤ w.off) := by native_decide

public theorem cert5 :
    k5.exit = .cond (.cmp .eq .W64 cursorS (.load 0 24 8)) label_10 ∧ k5.out.mem = [] ∧
    k5.out.reg .r14 = some cursorS ∧
    k5.out.reg .r12 = some (.bin .add .W64 (.reg .r12) (.reg .r12)) ∧
    keepsRegs (midS 112) k5.out [.rsp, .rbx, .rbp] = true := by native_decide

public theorem cert6 :
    k6.exit = .call NativeRustcVmX64.Vm.ScaledFill.entryLabel ∧
    (∀ w ∈ k6.out.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    k6.out.reg .rsp = some (.ptr 0 0) ∧ k6.out.reg .rdi = some (.reg .rbx) ∧
    k6.out.reg .rsi = some (.reg .r14) ∧ keepsRegs (midS 112) k6.out keptLoop = true := by native_decide

public theorem split_cert (i : Nat) (hi : 8 ≤ i) (hi' : i < 13) :
    exec b7 (splitS i) = some (guarded i) ∧ (guarded i).2 = .cond (.lit false) label_5 ∧
    exec b8 (guarded i).1 = some (counted i) ∧ (counted i).2 = .cond (.lit false) label_9 ∧
    (counted i).1.reg .r13 = some (.lit (2 ^ i)) ∧ (counted i).1.reg .r15 = some (.lit (24 * 2 ^ i)) ∧
    (∀ w ∈ (counted i).1.mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (∀ j < 8, findWrite 0 (32 + j) (counted i).1.mem = some (.reg .r14, j)) ∧
    keepsRegs (splitS i) (counted i).1 [.rsp, .rbx, .rbp, .r12, .r14] = true := by
  interval_cases i <;> native_decide

public theorem cert9 : k9.exit = .fall ∧ k9.out.mem = [] ∧
    k9.out.reg .r14 = some (.load 0 16 8) ∧
    keepsRegs (midS 112) k9.out [.rsp, .rbx, .rbp, .r12, .r13, .r15] = true := by native_decide

public theorem cert10 :
    k10.exit = .call NativeRustcVmX64.Vm.ScaledMul.entryLabel ∧
    (∀ w ∈ k10.out.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    k10.out.reg .rsp = some (.ptr 0 0) ∧ k10.out.reg .rdi = some (.reg .rbp) ∧
    k10.out.reg .rsi = some (.reg .rbx) ∧ k10.out.reg .rdx = some (.reg .r14) ∧
    keepsRegs (midS 112) k10.out keptLoop = true := by native_decide

public theorem cert11 :
    k11.exit = .cond (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))) label_8 ∧
    (∀ w ∈ k11.out.mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 1 j k11.out.mem = some (leftS 0, j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) k11.out.mem = some (leftS 8, j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) k11.out.mem = some (leftS 16, j)) ∧
    (∀ j < 8, findWrite 2 j k11.out.mem = some (.load 0 40 8, j)) ∧
    (∀ j < 8, findWrite 2 (8 + j) k11.out.mem = some (.load 0 48 8, j)) ∧
    (∀ j < 8, findWrite 2 (16 + j) k11.out.mem = some (.load 0 56 8, j)) ∧
    k11.out.reg .r13 = some (.bin .sub .W64 (.reg .r13) (.lit 1)) ∧
    k11.out.reg .r14 = some (.bin .add .W64 (.lit 24) (.reg .r14)) ∧
    keepsRegs pairS k11.out [.rsp, .rbx, .rbp, .r12, .r15] = true := by native_decide

public theorem cert12 : k12.exit = .jump label_9 ∧ k12.out.mem = [] ∧
    keepsRegs (midS 112) k12.out (.rsp :: keptLoop) = true := by native_decide

public theorem cert15 : k15.exit = .fall ∧ k15.out.mem = [] ∧
    k15.out.reg .rax = some (.lit 1) ∧ k15.out.reg .rdx = some (.load 0 8 8) ∧
    k15.out.reg .rsp = some (.ptr 0 8) := by native_decide

public theorem cert16 : k16.exit = .ret (.load 0 112 8) ∧ k16.out.mem = [] ∧
    restores slots 112 k16.out = true ∧ k16.out.reg .rax = some (.reg .rax) ∧
    k16.out.reg .rdx = some (.reg .rdx) := by native_decide

end NativeRustcVmX64.Field.EqKernelScaled
