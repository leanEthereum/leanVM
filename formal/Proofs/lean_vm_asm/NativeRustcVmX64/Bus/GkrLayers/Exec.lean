module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.GkrLayers
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.GkrLayers
public meta import NativeRustcVmX64.Transcript.Frame

/-! `gkr_layers`'s 48-byte frame, parity dispatch, step calls, and shared decrement. -/

namespace NativeRustcVmX64.Bus.GkrLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrLayers NativeRustcVmX64.Transcript

@[expose] public section

def slots : Slots := [(40, .r15), (32, .r14), (24, .r12), (16, .rbx)]
def entryS : SState := init [56] [(.rsp, .ptr 0 48)]
def headS : SState := init [56] [(.rsp, .ptr 0 8)]
def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
def parity : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.lit 1)) (.lit 0)).not
def decrement : Sym := .bin .add .W64 (.reg .rcx) (.reg .r15)
def more : SBool := (SBool.cmp .eq .W64 decrement (.lit 0)).not

def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)
def BodyOk (o : Nat) (S : SState) : Bool :=
  MidOk 48 o slots S && S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 8))

def preserved : List Reg64 := [.rbx, .r12, .r14, .r15]
def callOk (S : SState) (j : Nat) : Prop := BodyOk 0 S = true ∧
  S.reg .rdi = some (.reg .r12) ∧ S.reg .rsi = some (.lit j) ∧ S.reg .rdx = some (.reg .r14) ∧
  Keeps S preserved = true
instance (S : SState) (j : Nat) : Decidable (callOk S j) := by unfold callOk; infer_instance

def testOk (S : SState) (j : Nat) : Prop := BodyOk 8 S = true ∧ S.mem = [] ∧
  S.reg .rcx = some (.lit (2 ^ 64 - j)) ∧ Keeps S preserved = true
instance (S : SState) (j : Nat) : Decidable (testOk S j) := by unfold testOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 headS
sym_block run_b2 := exec b2 headS
sym_block run_b3 := exec b3 headS
sym_block run_b4 := exec b4 headS
sym_block run_b5 := exec b5 headS
sym_block run_b7 := exec b7 headS
sym_block run_b8 := exec b8 headS
sym_block run_b9 := exec b9 headS
sym_block run_b10 := exec b10 headS
sym_block run_b11 := exec b11 headS
sym_block run_b12 := exec b12 headS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) label_6) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 48 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    (after b0 entryS).reg .rbx = some (.bin .merge .W8 (.reg .rbx) (.lit 1)) ∧
    Keeps (after b0 entryS) [.rsi, .rdx, .rdi] = true := by decide +kernel

public theorem exit_b1 : exec b1 headS = some (after b1 headS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : BodyOk 8 (after b1 headS) = true ∧ (after b1 headS).mem = [] ∧
    (after b1 headS).reg .r12 = some (.reg .rdi) ∧ (after b1 headS).reg .r14 = some (.reg .rdx) ∧
    (after b1 headS).reg .r15 = some (.reg .rsi) ∧ Keeps (after b1 headS) [.rbx] = true := by
  decide +kernel

public theorem exit_b2 : exec b2 headS = some (after b2 headS, .cond parity label_7) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)
public theorem ok_b2 : BodyOk 8 (after b2 headS) = true ∧ (after b2 headS).mem = [] ∧
    Keeps (after b2 headS) preserved = true := by decide +kernel

public theorem exit_b3 : exec b3 headS = some (after b3 headS, .call NativeRustcVmX64.Vm.GkrStep.entryLabel) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : callOk (after b3 headS) 2 := by decide +kernel

public theorem exit_b4 : exec b4 headS = some (after b4 headS, .cond cAl.not label_8) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem ok_b4 : testOk (after b4 headS) 2 := by decide +kernel

public theorem exit_b5 : exec b5 headS = some (after b5 headS, .jump label_5) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : BodyOk 8 (after b5 headS) = true ∧ (after b5 headS).mem = [] := by decide +kernel

public theorem exit_b7 : exec b7 headS = some (after b7 headS, .call NativeRustcVmX64.Vm.GkrStep.entryLabel) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : callOk (after b7 headS) 1 := by decide +kernel

public theorem exit_b8 : exec b8 headS = some (after b8 headS, .cond cAl label_5) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
public theorem ok_b8 : testOk (after b8 headS) 1 := by decide +kernel

public theorem exit_b9 : exec b9 headS = some (after b9 headS, .cond more label_2) :=
  run_b9.trans (by rw [after_eq run_b9]; rfl)
public theorem ok_b9 : BodyOk 8 (after b9 headS) = true ∧ (after b9 headS).mem = [] ∧
    (after b9 headS).reg .r15 = some decrement ∧ Keeps (after b9 headS) [.rbx, .r12, .r14] = true := by
  decide +kernel

public theorem exit_b10 : exec b10 headS = some (after b10 headS, .jump label_6) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : BodyOk 8 (after b10 headS) = true ∧ (after b10 headS).mem = [] ∧
    Keeps (after b10 headS) [.rbx] = true := by decide +kernel

public theorem exit_b11 : exec b11 headS = some (after b11 headS, .fall) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : BodyOk 8 (after b11 headS) = true ∧ (after b11 headS).mem = [] ∧
    (after b11 headS).reg .rbx = some (.lit 0) := by decide +kernel

public theorem exit_b12 : exec b12 headS = some (after b12 headS, .ret (.load 0 48 8)) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : EpiOk 48 slots (after b12 headS) = true ∧ (after b12 headS).mem = [] ∧
    (after b12 headS).reg .rax = some (.un .trunc .W32 (.reg .rbx)) := by decide +kernel

end NativeRustcVmX64.Bus.GkrLayers
