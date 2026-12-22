module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Layout.Stack.Common
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW36Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PushClaim.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.PushClaim
public meta import NativeRustcVmX64.Layout.Stack.Common

/-! Symbolic blocks of `push_claim`: append a column and an initially empty point buffer, then
on `Buf::extend` success copy all three value limbs and increment the claim count. -/

namespace NativeRustcVmX64.Layout.PushClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PushClaim NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.Stack (WritesW)

@[expose] public section

def slots : Slots := [(24, .r15), (16, .r14), (8, .rbx)]
def strideX : Sym := .bin .mul .W64 (.load 1 0 8) (.lit 904)
/-- The next claim's address minus eight. -/
def slotX : Sym := .bin .add .W64 (.ptr 1 0) strideX
def retX : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 (.ptr 1 0) (.reg .r15))
def fullSym : SBool :=
  (SBool.cmp .ult .W64 (.load 1 0 8) (.lit 159)).not.and
    (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 159)).not
def failSym : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

def fullS : SState := init [8, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]
def entryS : SState :=
  init [40, 8, 904] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] [] [(slotX, (2, -8))]
def retS : SState :=
  init [40, 8, 904, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 3 0)] [] [] [(retX, (2, 0))]
def F0 : SState := after b0 fullS
def E0 : SState := after b0 entryS
def R2 : SState := after b2 retS

end

set_option Elab.async false

sym_block run_full := exec b0 fullS
sym_block run_b4 := exec b4 F0
sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 E0
sym_block run_b2 := exec b2 retS
sym_block run_b3 := exec b3 R2
sym_block run_b5 := exec b5 R2

public theorem exit_full : exec b0 fullS = some (F0, .cond fullSym label_3) :=
  run_full.trans (by rw [show F0 = _ from after_eq run_full]; rfl)
public theorem exit_b4 : exec b4 F0 = some (after b4 F0, .ret (.load 0 0 8)) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : EpiOk 0 [] (after b4 F0) = true ∧ (after b4 F0).mem = [] ∧
    (after b4 F0).reg .rax = some (.lit 0) := by decide +kernel
public theorem exit_b0 : exec b0 entryS = some (E0, .cond fullSym label_3) :=
  run_b0.trans (by rw [show E0 = _ from after_eq run_b0]; rfl)
public theorem exit_b1 : exec b1 E0 = some (after b1 E0, .call NativeRustcVmX64.Vm.BufEW36Extend.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : ProOk 32 0 slots (after b1 E0) = true ∧
    (∀ w ∈ (after b1 E0).mem, (w.r = 0 ∧ w.off + w.n ≤ 32) ∨ (w.r = 2 ∧ w.off + w.n ≤ 16)) ∧
    WritesW 2 [(0, .reg .rsi), (8, .lit 0)] (after b1 E0) = true ∧
    (after b1 E0).reg .rdi = some (.bin .add .W64 (.lit 16) (.bin .add .W64 strideX (.ptr 1 0))) ∧
    (after b1 E0).reg .rsi = some (.reg .rdx) ∧ (after b1 E0).reg .rdx = some (.reg .rcx) ∧
    (after b1 E0).reg .r14 = some (.ptr 1 0) ∧ (after b1 E0).reg .r15 = some strideX ∧
    (after b1 E0).reg .rbx = some (.reg .r8) := by decide +kernel
public theorem exit_b2 : exec b2 retS = some (R2, .cond failSym label_4) :=
  run_b2.trans (by rw [show R2 = _ from after_eq run_b2]; rfl)
public theorem exit_b3 : exec b3 R2 = some (after b3 R2, .ret (.load 0 32 8)) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem end_b3 : EpiOk 32 slots (after b3 R2) = true ∧
    (∀ w ∈ (after b3 R2).mem,
      (w.r = 1 ∧ w.off + w.n ≤ 8) ∨ (w.r = 2 ∧ 880 ≤ w.off ∧ w.off + w.n ≤ 904)) ∧
    WritesW 1 [(0, .bin .add .W64 (.load 1 0 8) (.lit 1))] (after b3 R2) = true ∧
    WritesW 2 [(880, .load 3 0 8), (888, .load 3 8 8), (896, .load 3 16 8)] (after b3 R2) = true ∧
    (after b3 R2).reg .rax = some (.bin .merge .W8 retX (.lit 1)) := by decide +kernel
public theorem exit_b5 : exec b5 R2 = some (after b5 R2, .ret (.load 0 32 8)) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem end_b5 : EpiOk 32 slots (after b5 R2) = true ∧ (after b5 R2).mem = [] ∧
    (after b5 R2).reg .rax = some (.lit 0) := by decide +kernel

end NativeRustcVmX64.Layout.PushClaim
