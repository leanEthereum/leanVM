module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Transcript.ReadScalars.Count
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Transcript.ReadScalars.Count

/-!
# `TState::read_scalars`' blocks, run by the symbolic executor (x86-64)

The 112-byte frame holds `read_scalar`'s 32-byte option at offset 32 and a scratch
EW at offset 8. R14 is the output base; RBX and R13 track the byte offset and limit.
The store block uses the computed cursor as an alias for the output region.
-/

namespace NativeRustcVmX64.Transcript.ReadScalars

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadScalars

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def entryS : SState := init [120] [(.rsp, .ptr 0 112)]
def S0 : SState := after b0 entryS
def callS : SState := init [120] [(.rsp, .ptr 0 8), (.r12, .ptr 0 32)]
def outAddr : Sym := .bin .add .W64 (.reg .r14) (.reg .rbx)
def storeS : SState := init [120, 24] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40)]
  (aliases := [(outAddr, (1, 0))])
def doneS : SState := init [120] [(.rsp, .ptr 0 8)]

/-- An end's epilogue: the registers restored, nothing written, RAX's value. -/
def EndOk (S : SState) (v : Sym) : Prop :=
  EpiOk 112 slots S = true ∧ S.mem = [] ∧ S.reg .rax = some v

instance (S : SState) (v : Sym) : Decidable (EndOk S v) := by unfold EndOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 S0
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 doneS
sym_block run_b4 := exec b4 storeS
sym_block run_b5 := exec b5 doneS
sym_block run_b6 := exec b6 (after b3 doneS)
sym_block run_b7r := exec b7 (after b6 (after b3 doneS))
sym_block run_b8r := exec b8 (after b7 (after b6 (after b3 doneS)))
sym_block run_b7e := exec b7 (after b5 doneS)
sym_block run_b8e := exec b8 (after b7 (after b5 doneS))
sym_block run_b8a := exec b8 S0

public theorem exit_b0 : exec b0 entryS = some (S0, .cond
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))
    NativeRustcVmX64.Vm.TStateReadScalars.label_7) :=
  run_b0.trans (by rw [show S0 = _ from after_eq run_b0])
public theorem ok_b8a : keeps entryS (after b8 S0) = true ∧ (after b8 S0).mem = [] ∧
    (after b8 S0).reg .rsp = some (.ptr 0 120) ∧
    (after b8 S0).reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by
  native_decide
public theorem exit_b8a : exec b8 S0 = some (after b8 S0, .ret (.load 0 112 8)) :=
  run_b8a.trans (by rw [after_eq run_b8a])
public theorem ok_b1 : ProOk 112 8 slots (after b1 S0) = true ∧
    (∀ w ∈ (after b1 S0).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b1 S0).reg .r15 = some (.reg .rdi) ∧ (after b1 S0).reg .r14 = some (.reg .rsi) ∧
    (after b1 S0).reg .r13 = some BulkCount.initial ∧ (after b1 S0).reg .rbx = some (.lit 0) ∧
    (after b1 S0).reg .r12 = some (.ptr 0 32) ∧ (after b1 S0).reg .rbp = some (.ptr 0 40) := by
  native_decide
public theorem ok_b2 : MidOk 112 0 slots (after b2 callS) = true ∧
    (∀ w ∈ (after b2 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 callS).reg .rdi = some (.ptr 0 32) ∧ (after b2 callS).reg .rsi = some (.reg .r15) ∧
    (after b2 callS).reg .r15 = some (.reg .r15) ∧ (after b2 callS).reg .r14 = some (.reg .r14) ∧
    (after b2 callS).reg .r13 = some (.reg .r13) ∧ (after b2 callS).reg .rbx = some (.reg .rbx) ∧
    (after b2 callS).reg .r12 = some (.ptr 0 32) ∧ (after b2 callS).reg .rbp = some (.reg .rbp) := by
  native_decide
public theorem exit_b3 : exec b3 doneS = some (after b3 doneS, .cond
    (SBool.cmp .eq .W32 (.load 0 32 4) (.lit 1)).not NativeRustcVmX64.Vm.TStateReadScalars.label_5) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : MidOk 112 8 slots (after b3 doneS) = true ∧ (after b3 doneS).mem = [] ∧
    (after b3 doneS).reg .r15 = some (.reg .r15) ∧ (after b3 doneS).reg .r14 = some (.reg .r14) ∧
    (after b3 doneS).reg .r13 = some (.reg .r13) ∧ (after b3 doneS).reg .rbx = some (.reg .rbx) ∧
    (after b3 doneS).reg .r12 = some (.reg .r12) ∧ (after b3 doneS).reg .rbp = some (.reg .rbp) := by
  native_decide
public theorem exit_b4 : exec b4 storeS = some (after b4 storeS,
    .cond (BulkCount.more .r13 .rbx) NativeRustcVmX64.Vm.TStateReadScalars.label_2) :=
  run_b4.trans (by rw [after_eq run_b4, BulkCount.more, BulkCount.next])
public theorem ok_b4 : MidOk 112 8 slots (after b4 storeS) = true ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b4 storeS).mem = some (.load 0 40 8, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b4 storeS).mem = some (.load 0 48 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b4 storeS).mem = some (.load 0 56 8, t)) ∧
    (∀ w ∈ (after b4 storeS).mem, (w.r = 1 ∧ w.off + w.n ≤ 24) ∨ (w.r = 0 ∧ w.off + w.n ≤ 32)) ∧
    (after b4 storeS).reg .r15 = some (.reg .r15) ∧ (after b4 storeS).reg .r14 = some (.reg .r14) ∧
    (after b4 storeS).reg .r13 = some (.reg .r13) ∧ (after b4 storeS).reg .rbx = some (BulkCount.next .rbx) ∧
    (after b4 storeS).reg .r12 = some (.reg .r12) ∧ (after b4 storeS).reg .rbp = some (.ptr 0 40) := by
  native_decide
public theorem exit_b6 : exec b6 (after b3 doneS) = some (after b6 (after b3 doneS), .fall) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem exit_b8r : exec b8 (after b7 (after b6 (after b3 doneS))) =
    some (after b8 (after b7 (after b6 (after b3 doneS))), .ret (.load 0 112 8)) :=
  run_b8r.trans (by rw [after_eq run_b8r])
public theorem end_r : EndOk (after b8 (after b7 (after b6 (after b3 doneS)))) (.lit 0) := by native_decide
public theorem exit_b5 : exec b5 doneS = some (after b5 doneS, .jump NativeRustcVmX64.Vm.TStateReadScalars.label_6) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem exit_b8e : exec b8 (after b7 (after b5 doneS)) =
    some (after b8 (after b7 (after b5 doneS)), .ret (.load 0 112 8)) :=
  run_b8e.trans (by rw [after_eq run_b8e])
public theorem end_e : EndOk (after b8 (after b7 (after b5 doneS))) (.bin .merge .W8 (.reg .rax) (.lit 1)) := by
  native_decide

end NativeRustcVmX64.Transcript.ReadScalars
