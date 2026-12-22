module

public import NativeRustcVmX64.Layout.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate
public meta import Bridge.NativeRustcVmX64.Code.Vm.Evaluate
public meta import NativeRustcVmX64.Layout.Common

/-! The 192-byte frame includes the call return slot, locals below offset 144, and six saved registers.
`termS`, `colS`, `elemS`, and `outS` add one region for that block's external access. -/

namespace NativeRustcVmX64.Layout.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Evaluate NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (after freeRegs keepsAll keepsRegs restores)

@[expose] public section

abbrev entryS : SState := frameS 192
abbrev regsS : SState := init []

def termAddr : Sym := .bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.reg .r13) (.lit 5))
def termS : SState := init [200, 32] [(.rsp, .ptr 0 8)] [] [] [(termAddr, 1, 0)]
def colS : SState := init [200, 2] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

def elemAddr : Sym := .bin .add .W64 (.reg .r15)
  (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))
def elemS : SState := init [200, 24] [(.rsp, .ptr 0 8)] [] [] [(elemAddr, 1, 0)]

def outS : SState := init [200, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 64 8, 1, 0)]
def b12a : List Directive := b12.take 5
def b12b : List Directive := b12.drop 5

def slots : List (Nat × Reg64) :=
  [(184, .rbp), (176, .r15), (168, .r14), (160, .r13), (152, .r12), (144, .rbx)]

def keepCore : List Reg64 := [.r12, .r13, .r14, .r15]
def keepInner : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b11 := exec b11 (after b0 entryS)
sym_block run_b3 := exec b3 (midS 192)
sym_block run_b4 := exec b4 termS
sym_block run_b5 := exec b5 (midS 192)
sym_block run_b9 := exec b9 colS
sym_block run_b6 := exec b6 elemS
sym_block run_b10 := exec b10 (midS 192)
sym_block run_b7 := exec b7 (midS 192)
sym_block run_b8 := exec b8 regsS
sym_block run_b12a := exec b12a outS
sym_block run_b12b := exec b12b (midS 192)

@[expose] public def EntryOk (S : SState) : Prop :=
  (∀ p ∈ slots, p.1 + 8 ≤ 192 ∧ ∀ i < 8, findWrite 0 (p.1 + i) S.mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, S.reg r = some (.reg r)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (64 + i) S.mem = some (.reg .rdi, i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) S.mem = some (.reg .rsi, i)) ∧
    (∀ i < 8, findWrite 0 (80 + i) S.mem = some (.reg .rdx, i)) ∧
    S.reg .rsi = some (.lit 0) ∧ S.reg .rdx = some (.lit 0) ∧ S.reg .rcx = some (.lit 0)

public theorem b1_entry : EntryOk (after b1 (after b0 entryS)) ∧
    (after b1 (after b0 entryS)).reg .r13 = some (.lit 0) ∧
    (after b1 (after b0 entryS)).reg .r14 = some (.reg .r8) ∧
    (after b1 (after b0 entryS)).reg .r15 = some (.reg .rcx) ∧
    (after b1 (after b0 entryS)).reg .r12 = some (.ptr 0 40) := by
  unfold EntryOk; decide +kernel

public theorem b11_entry : EntryOk (after b11 (after b0 entryS)) := by
  unfold EntryOk; decide +kernel

@[expose] public def degreeS : Sym := .un (.zext .W16) .W32 (.load 1 0 2)
@[expose] public def badDegree : SBool := .not (.cmp .ult .W64 degreeS (.lit 3))
@[expose] public def rbxS : Sym := .ite badDegree (.lit 2) (.bin .add .W64 termAddr (.lit 2))

public theorem b4_facts : keepsRegs termS (after b4 termS) (.rsp :: freeRegs slots) = true ∧
    keepsRegs termS (after b4 termS) keepCore = true ∧
    (∀ w ∈ (after b4 termS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ w ∈ (after b4 termS).mem, w.r = 0 ∧ (w.off + w.n ≤ 64 ∨ 88 ≤ w.off)) ∧
    (∀ i < 8, findWrite 0 (88 + i) (after b4 termS).mem = some (.reg .rsi, i)) ∧
    (∀ i < 8, findWrite 0 (96 + i) (after b4 termS).mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (104 + i) (after b4 termS).mem = some (.reg .rcx, i)) ∧
    (∀ o ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (16 + o + i) (after b4 termS).mem =
      some (.load 1 (8 + o) 8, i)) ∧
    (after b4 termS).reg .rbp = some degreeS ∧ (after b4 termS).reg .rbx = some rbxS := by
  decide +kernel

public theorem b5_facts : keepsAll (midS 192) (after b5 (midS 192)) (freeRegs slots) = true ∧
    keepsRegs (midS 192) (after b5 (midS 192)) keepCore = true := by
  decide +kernel

public theorem b9_facts : keepsRegs colS (after b9 colS) (.rsp :: freeRegs slots) = true ∧
    keepsRegs colS (after b9 colS) keepInner = true ∧
    (∀ w ∈ (after b9 colS).mem, w.r = 0 ∧ 112 ≤ w.off ∧ w.off + w.n ≤ 144) ∧
    (∀ o ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (112 + o + i) (after b9 colS).mem =
      some (.load 0 (16 + o) 8, i)) ∧
    (after b9 colS).reg .rax = some (.un (.zext .W16) .W32 (.load 1 0 2)) := by
  decide +kernel

public theorem b6_facts : keepsRegs elemS (after b6 elemS) (.rsp :: freeRegs slots) = true ∧
    keepsRegs elemS (after b6 elemS) keepInner = true ∧
    (∀ w ∈ (after b6 elemS).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64) ∧
    (∀ o ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (40 + o + i) (after b6 elemS).mem = some (.load 1 o 8, i)) := by
  decide +kernel

public theorem b10_facts : keepsRegs (midS 192) (after b10 (midS 192)) (.rsp :: freeRegs slots) = true ∧
    keepsRegs (midS 192) (after b10 (midS 192)) keepInner = true ∧
    (∀ w ∈ (after b10 (midS 192)).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64) ∧
    (∀ o ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (40 + o + i) (after b10 (midS 192)).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem b7_call : keepsRegs (midS 192) (after b7 (midS 192)) (freeRegs slots) = true ∧
    keepsRegs (midS 192) (after b7 (midS 192)) keepInner = true ∧
    (after b7 (midS 192)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b7 (midS 192)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b7 (midS 192)).reg .rdi = some (.ptr 0 16) ∧
    (after b7 (midS 192)).reg .rsi = some (.ptr 0 112) ∧
    (after b7 (midS 192)).reg .rdx = some (.reg .r12) := by
  decide +kernel

public theorem b8_facts : keepsAll regsS (after b8 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b8 regsS) keepCore = true ∧
    (after b8 regsS).reg .rbx = some (.bin .add .W64 (.lit 2) (.reg .rbx)) ∧
    (after b8 regsS).reg .rbp = some (.bin .sub .W64 (.reg .rbp) (.lit 1)) := by
  decide +kernel

public theorem b3_facts : keepsAll (midS 192) (after b3 (midS 192)) (freeRegs slots) = true ∧
    keepsRegs (midS 192) (after b3 (midS 192)) [.r12, .r14, .r15] = true ∧
    (after b3 (midS 192)).reg .rsi = some (.bin .xor .W64 (.load 0 88 8) (.load 0 16 8)) ∧
    (after b3 (midS 192)).reg .rdx = some (.bin .xor .W64 (.load 0 96 8) (.load 0 24 8)) ∧
    (after b3 (midS 192)).reg .rcx = some (.bin .xor .W64 (.load 0 104 8) (.load 0 32 8)) ∧
    (after b3 (midS 192)).reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) := by
  decide +kernel

public theorem b12a_facts : keepsRegs outS (after b12a outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b12a outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b12a outS).mem = some (.reg .rsi, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b12a outS).mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b12a outS).mem = some (.reg .rcx, i)) := by
  decide +kernel

public theorem b12b_facts : restores slots 192 (after b12b (midS 192)) = true ∧
    (after b12b (midS 192)).mem = [] := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 144 ≤ p.1 ∧ p.1 + 8 ≤ 192 := by decide

end NativeRustcVmX64.Layout.Evaluate
