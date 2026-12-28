module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts
public import Bridge.NativeRustcVmX64.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# `verify_gkr_grand_products`' blocks, run by the symbolic executor (x86-64)

Region 0 includes the return address and the 128 bytes below it (the body RSP is at
offset 8). The two scalar reads reuse the 32-byte slot at 64; the shared root is saved
at 16 and the count at 40. `sS` adds the GKR state at R14 to initialize, and `oS` adds
the result at RBX for the two exits.
-/

namespace NativeRustcVmX64.Bus.VerifyGkr

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyGkrGrandProducts
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(120, .r15), (112, .r14), (104, .r12), (96, .rbx)]

/-- At the entry. -/
def entryS : SState := init [136] [(.rsp, .ptr 0 128)]
/-- In the body. -/
def headS : SState := init [136] [(.rsp, .ptr 0 8)]
/-- In the body, the `GkrStateW` region 1 (R14). -/
def sS : SState := init [136, 1592] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
/-- In the body, the output region 1 (RBX). -/
def oS : SState := init [136, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The callee-saved registers a block keeps. -/
def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- An end: the epilogue, RAX the tag `v`, the tag word written at the output. -/
def EndOk (S : SState) (v : Nat) : Bool :=
  EpiOk 128 slots S && S.reg .rax == some (.lit v) &&
    S.mem.all (fun w ↦ w.r == 1 && decide (w.off + w.n ≤ 32))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 headS
sym_block run_b2 := exec b2 headS
sym_block run_b3 := exec b3 headS
sym_block run_b4 := exec b4 sS
sym_block run_b5 := exec b5 headS
sym_block run_b6 := exec b6 oS
sym_block run_b8s := exec b8 (after b6 oS)
sym_block run_b7 := exec b7 oS
sym_block run_b8f := exec b8 (after b7 oS)

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 128 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 96 ≤ w.off)) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 64) ∧ (after b0 entryS).reg .rsi = some (.reg .rsi) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧ (after b0 entryS).reg .r12 = some (.reg .rsi) ∧
    (after b0 entryS).reg .r14 = some (.reg .rcx) ∧ (after b0 entryS).reg .r15 = some (.reg .rdx) := by
  decide +kernel

public theorem exit_b1 : exec b1 headS = some (after b1 headS,
    .cond (SBool.cmp .eq .W32 (.load 0 64 4) (.lit 1)).not NativeRustcVmX64.Vm.VerifyGkrGrandProducts.label_5) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 128 8 slots (after b1 headS) = true ∧ (after b1 headS).mem = [] ∧
    Keeps (after b1 headS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b2 : exec b2 headS = some (after b2 headS,
    .call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 128 0 slots (after b2 headS) = true ∧
    (∀ w ∈ (after b2 headS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ (16 ≤ w.off ∧ w.off + w.n ≤ 40))) ∧
    (after b2 headS).reg .rdi = some (.ptr 0 64) ∧ (after b2 headS).reg .rsi = some (.reg .r12) ∧
    WordW 0 16 (.load 0 72 8) (after b2 headS) ∧
    WordW 0 24 (.load 0 80 8) (after b2 headS) ∧
    WordW 0 32 (.load 0 88 8) (after b2 headS) ∧
    Keeps (after b2 headS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b3 : exec b3 headS = some (after b3 headS,
    .cond (.cmp .eq .W8 (.load 0 64 1) (.lit 0)) NativeRustcVmX64.Vm.VerifyGkrGrandProducts.label_5) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : MidOk 128 8 slots (after b3 headS) = true ∧ (after b3 headS).mem = [] ∧
    Keeps (after b3 headS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b4 : exec b4 sS = some (after b4 sS,
    .call NativeRustcVmX64.Vm.GkrLayers.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 128 0 slots (after b4 sS) = true ∧
    (∀ w ∈ (after b4 sS).mem,
      (w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ (40 ≤ w.off ∧ w.off + w.n ≤ 64))) ∨
      (w.r = 1 ∧ w.off + w.n ≤ 80)) ∧
    WordW 1 0 (.load 0 16 8) (after b4 sS) ∧
    WordW 1 8 (.load 0 24 8) (after b4 sS) ∧
    WordW 1 16 (.load 0 32 8) (after b4 sS) ∧
    WordW 1 24 (.load 0 16 8) (after b4 sS) ∧
    WordW 1 32 (.load 0 24 8) (after b4 sS) ∧
    WordW 1 40 (.load 0 32 8) (after b4 sS) ∧
    WordW 1 48 (.load 0 72 8) (after b4 sS) ∧
    WordW 1 56 (.load 0 80 8) (after b4 sS) ∧
    WordW 1 64 (.load 0 88 8) (after b4 sS) ∧
    WordW 1 72 (.lit 0) (after b4 sS) ∧
    WordW 0 40 (.load 0 72 8) (after b4 sS) ∧
    WordW 0 48 (.load 0 80 8) (after b4 sS) ∧
    WordW 0 56 (.load 0 88 8) (after b4 sS) ∧
    (after b4 sS).reg .rdi = some (.reg .r12) ∧ (after b4 sS).reg .rsi = some (.reg .r15) ∧
    (after b4 sS).reg .rdx = some (.ptr 1 0) ∧
    (after b4 sS).reg .r14 = some (.ptr 1 0) ∧
    Keeps (after b4 sS) [.rbx, .r12, .r15] = true := by
  decide +kernel

public theorem exit_b5 : exec b5 headS = some (after b5 headS,
    .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))
      NativeRustcVmX64.Vm.VerifyGkrGrandProducts.label_5) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 128 8 slots (after b5 headS) = true ∧ (after b5 headS).mem = [] ∧
    Keeps (after b5 headS) [.rbx, .r12, .r14, .r15] = true := by
  decide +kernel

public theorem exit_b6 : exec b6 oS = some (after b6 oS, .jump NativeRustcVmX64.Vm.VerifyGkrGrandProducts.label_6) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem exit_b8s : exec b8 (after b6 oS) = some (after b8 (after b6 oS), .ret (.load 0 128 8)) :=
  run_b8s.trans (by rw [after_eq run_b8s])
public theorem ok_b8s : EndOk (after b8 (after b6 oS)) 1 = true ∧
    WordW 1 0 (.lit 1) (after b8 (after b6 oS)) ∧
    WordW 1 8 (.load 0 40 8) (after b8 (after b6 oS)) ∧
    WordW 1 16 (.load 0 48 8) (after b8 (after b6 oS)) ∧
    WordW 1 24 (.load 0 56 8) (after b8 (after b6 oS)) := by
  decide +kernel

public theorem exit_b7 : exec b7 oS = some (after b7 oS, .fall) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem exit_b8f : exec b8 (after b7 oS) = some (after b8 (after b7 oS), .ret (.load 0 128 8)) :=
  run_b8f.trans (by rw [after_eq run_b8f])
public theorem ok_b8f : EndOk (after b8 (after b7 oS)) 0 = true ∧
    WordW 1 0 (.lit 0) (after b8 (after b7 oS)) := by
  decide +kernel

end NativeRustcVmX64.Bus.VerifyGkr
