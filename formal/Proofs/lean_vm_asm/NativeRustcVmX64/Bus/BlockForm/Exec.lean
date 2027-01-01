module

public import NativeRustcVmX64.Bus.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.BlockForm
public import Bridge.NativeRustcVmX64.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.BlockForm
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `block_form`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the frame (112 bytes plus the caller return address); `entryS` also maps
the output and coefficient. `tupS` maps `TUPLES`; `wS` maps one weight. Both weight
branches write a local EW at offset 16, passed by pointer to `add_scaled`.
The loop head is `b8` (`NativeRustcVmX64.Vm.BlockForm.label_4`).
-/

namespace NativeRustcVmX64.Bus.BlockForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BlockForm
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus
open NativeRustcVm.Layout (formBufBytes)

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]


def pro : List Directive := b0.take 17
def initForm : List Directive := b0.drop 17

def proS : SState := init [120, 24] [(.rsp, .ptr 0 112), (.rcx, .ptr 1 0)]
def initFormS : SState := init [120, lit% formBufBytes] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0)]
def tupS : SState := init [120, 2288] [(.rsp, .ptr 0 8)] [((NativeRustcVmX64.itemLabel .tuples), 1)] [(.reg .rdi, 143)]
def midS : SState := init [120] [(.rsp, .ptr 0 8)]
def wS : SState := init [120, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

/-- A span word of `TUPLES`, at the tuple RDI. -/
def spanWord (o : Nat) : Sym := slotLoad [] 1 o 16 8 (.reg .rdi) 0 142

/-- `b0`'s exit condition: past `TUPLES`. -/
def c0 : SBool :=
  (SBool.cmp .ult .W64 (.reg .rdi) (.lit 142)).not.and (SBool.cmp .eq .W64 (.reg .rdi) (.lit 142)).not

end

set_option Elab.async false

sym_block run_pro := exec pro proS
sym_block run_initForm := exec initForm initFormS
sym_block run_b1 := exec b1 tupS
sym_block run_b3 := exec b3 midS
sym_block run_b5 := exec b5 wS
sym_block run_b6 := exec b6 midS
sym_block run_b7 := exec b7 midS
sym_block run_b8 := exec b8 midS
sym_block run_b9 := exec b9 midS
sym_block run_b10 := exec b10 midS
sym_block run_b11 := exec b11 midS
sym_block run_b12 := exec b12 midS

public theorem ok_pro : ProOk 112 8 slots (after pro proS) = true ∧
    (∀ w ∈ (after pro proS).mem, w.r = 0) ∧
    Wrote 0 [(56, .reg .rdx), (18, .load 1 0 8), (26, .load 1 8 8), (34, .load 1 16 8)]
      (after pro proS) ∧
    (after pro proS).reg .rbx = some (.reg .r8) ∧
    (after pro proS).reg .r15 = some (.reg .rsi) ∧
    Keeps [.r8, .rdi] (after pro proS) := by
  decide +kernel

public theorem ok_initForm : MidOk 112 8 slots (after initForm initFormS) = true ∧
    (∀ w ∈ (after initForm initFormS).mem, w.r = 1 ∧ w.off + w.n ≤ lit% formBufBytes) ∧
    Wrote 1 [(0, .lit 1), (14, .load 0 16 8), (22, .load 0 24 8), (30, .load 0 32 8)]
      (after initForm initFormS) ∧
    (∀ i < 2, findWrite 1 (8 + i) (after initForm initFormS).mem = some (.lit 0, i)) ∧
    (∀ i < 2, findWrite 1 (38 + i) (after initForm initFormS).mem =
      some (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 0 40 2)), i)) ∧
    Keeps [.r15, .rdi] (after initForm initFormS) := by
  decide +kernel

public theorem exit_initForm : (exec initForm initFormS).map (·.2) =
    some (.cond c0 NativeRustcVmX64.Vm.BlockForm.label_1) := by
  rw [run_initForm]; rfl

public theorem size_pro : pro.length = 17 := by decide

public theorem ok_b1 : MidOk 112 8 slots (after b1 tupS) = true ∧ (after b1 tupS).mem = [] ∧
    (after b1 tupS).reg .rbp = some (spanWord 0) ∧
    (after b1 tupS).reg .r14 = some (.bin .add .W64 (spanWord 0) (spanWord 8)) ∧
    Keeps [.rbx, .r15] (after b1 tupS) := by
  decide +kernel

public theorem exit_b1 : (exec b1 tupS).map (·.2) = some (.jump NativeRustcVmX64.Vm.BlockForm.label_3) := by
  rw [run_b1]; rfl

public theorem ok_b3 : MidOk 112 8 slots (after b3 midS) = true ∧
    (∀ w ∈ (after b3 midS).mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 56) ∧
    Wrote 0 [(48, .reg .r14)] (after b3 midS) ∧
    (after b3 midS).reg .r14 = some (.ite (.cmp .ult .W64 (.reg .r14) (.reg .rbp)) (.lit 0)
      (.bin .sub .W64 (.reg .r14) (.reg .rbp))) ∧
    (after b3 midS).reg .r13 = some (.lit 0) ∧
    Keeps [.rbx, .rbp, .r15] (after b3 midS) := by
  decide +kernel

public theorem exit_b3 : (exec b3 midS).map (·.2) = some (.jump NativeRustcVmX64.Vm.BlockForm.label_4) := by
  rw [run_b3]; rfl

public theorem ok_b8 : MidOk 112 8 slots (after b8 midS) = true ∧ (after b8 midS).mem = [] ∧
    (after b8 midS).reg .r12 = some (.bin .add .W64 (.reg .r13) (.reg .rbp)) ∧
    Keeps [.rbx, .rbp, .r13, .r14, .r15] (after b8 midS) := by
  decide +kernel

public theorem exit_b8 : (exec b8 midS).map (·.2) =
    some (.cond (.cmp .eq .W64 (.reg .r14) (.reg .r13)) NativeRustcVmX64.Vm.BlockForm.label_9) := by
  rw [run_b8]; rfl

public theorem ok_b9 : MidOk 112 0 slots (after b9 midS) = true ∧
    (∀ w ∈ (after b9 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b9 midS).reg .rdi = some (.reg .r12) ∧
    Keeps [.rbx, .rbp, .r12, .r13, .r14, .r15] (after b9 midS) := by
  decide +kernel

public theorem ok_b10 : MidOk 112 8 slots (after b10 midS) = true ∧ (after b10 midS).mem = [] ∧
    Keeps [.rax, .rdx, .rbx, .rbp, .r12, .r13, .r14, .r15] (after b10 midS) := by
  decide +kernel

public theorem exit_b10 : (exec b10 midS).map (·.2) =
    some (.cond (.cmp .ult .W64 (.reg .r13) (.load 0 56 8)) NativeRustcVmX64.Vm.BlockForm.label_7) := by
  rw [run_b10]; rfl

public theorem ok_b11 : MidOk 112 8 slots (after b11 midS) = true ∧
    (∀ w ∈ (after b11 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    Wrote 0 [(16, .lit 0), (24, .lit 0), (32, .lit 0)] (after b11 midS) ∧
    Keeps [.rax, .rdx, .rbx, .rbp, .r12, .r13, .r14, .r15] (after b11 midS) := by
  decide +kernel

public theorem exit_b11 : (exec b11 midS).map (·.2) = some (.jump NativeRustcVmX64.Vm.BlockForm.label_8) := by
  rw [run_b11]; rfl

public theorem ok_b5 : MidOk 112 8 slots (after b5 wS) = true ∧
    (∀ w ∈ (after b5 wS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    Wrote 0 [(16, .load 1 0 8), (24, .load 1 8 8), (32, .load 1 16 8)] (after b5 wS) ∧
    Keeps [.rax, .rdx, .rbx, .rbp, .r12, .r13, .r14] (after b5 wS) ∧
    (after b5 wS).reg .r15 = some (.ptr 1 0) := by
  decide +kernel

public theorem exit_b5 : (exec b5 wS).map (·.2) = some .fall := by
  rw [run_b5]; rfl

public theorem ok_b6 : MidOk 112 0 slots (after b6 midS) = true ∧
    (∀ w ∈ (after b6 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b6 midS).reg .rdi = some (.reg .rbx) ∧ (after b6 midS).reg .rsi = some (.reg .rax) ∧
    (after b6 midS).reg .rcx = some (.ptr 0 16) ∧
    Keeps [.rdx, .rbx, .rbp, .r12, .r13, .r14, .r15] (after b6 midS) := by
  decide +kernel

public theorem ok_b7 : MidOk 112 8 slots (after b7 midS) = true ∧ (after b7 midS).mem = [] ∧
    (after b7 midS).reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧
    (after b7 midS).reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    Keeps [.rbx, .rbp, .r12, .r14] (after b7 midS) := by
  decide +kernel

public theorem exit_b7 : (exec b7 midS).map (·.2) = some (.cond (.cmp .eq .W8
    (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)) NativeRustcVmX64.Vm.BlockForm.label_9) := by
  rw [run_b7]; rfl

public theorem ok_b12 : EpiOk 112 slots (after b12 midS) = true ∧ (after b12 midS).mem = [] ∧
    (after b12 midS).reg .rax = some (.bin .merge .W8 (.reg .rax)
      (.ite (SBool.cmp .ult .W64 (.reg .r12) (.load 0 48 8)).not (.lit 1) (.lit 0))) := by
  decide +kernel

public theorem exit_b12 : (exec b12 midS).map (·.2) = some (.ret (.load 0 112 8)) := by
  rw [run_b12]; rfl

end NativeRustcVmX64.Bus.BlockForm
