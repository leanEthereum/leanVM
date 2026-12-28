module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.ReadOod
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ReadOod
public meta import NativeRustcVmX64.Transcript.Frame

/-! The length check, two transcript calls, and cubic result stores of `read_ood`. -/

namespace NativeRustcVmX64.Layout.ReadOod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ReadOod NativeRustcVmX64.Transcript

@[expose] public section

abbrev F : Nat := 80

def slots : Slots := [(72, .r14), (64, .rbx)]

def entryS : SState := init [88, 752] [(.rsp, .ptr 0 80), (.rdx, .ptr 1 0)]
def outS : SState := init [88, 752] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def callS : SState := init [88] [(.rsp, .ptr 0 8)]

def bigSym : SBool :=
  (SBool.cmp .ult .W64 (.reg .rsi) (.lit 30)).not.and (SBool.cmp .eq .W64 (.reg .rsi) (.lit 30)).not

def tagFail : SBool := (SBool.cmp .eq .W32 (.load 0 8 4) (.lit 1)).not

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 outS
sym_block run_b4 := exec b4 (after b3 outS)
sym_block run_b6 := exec b6 (after b3 outS)

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond bigSym label_3) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)

public theorem exit_b1 : exec b1 (after b0 entryS) =
    some (after b1 (after b0 entryS), .call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem ok_b1 : let S := after b1 (after b0 entryS)
    ProOk F 0 slots S = true ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ F) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8)) ∧
    (∀ t < 8, findWrite 1 t S.mem = some (.reg .rsi, t)) ∧
    S.reg .rdi = some (.reg .rdi) ∧ S.reg .rsi = some (.ptr 1 8) ∧
    S.reg .rdx = some (.reg .rsi) ∧ S.reg .rbx = some (.ptr 1 0) ∧ S.reg .r14 = some (.reg .rdi) := by
  decide +kernel

public theorem exit_b2 : exec b2 callS = some (after b2 callS,
    .call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem ok_b2 : MidOk F 0 slots (after b2 callS) = true ∧
    (∀ w ∈ (after b2 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 callS).reg .rdi = some (.ptr 0 8) ∧ (after b2 callS).reg .rsi = some (.reg .r14) ∧
    (after b2 callS).reg .rbx = some (.reg .rbx) := by
  decide +kernel

public theorem exit_b3 : exec b3 outS = some (after b3 outS, .cond tagFail label_4) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)

public theorem exit_b4 : exec b4 (after b3 outS) =
    some (after b4 (after b3 outS), .ret (.load 0 80 8)) :=
  run_b4.trans (by rw [after_eq run_b4])

public theorem ok_b4 : let S := after b4 (after b3 outS)
    EpiOk F slots S = true ∧
    S.reg .rax = some (.bin .merge .W8 (.load 0 32 8) (.lit 1)) ∧
    (∀ t < 8, findWrite 1 (728 + t) S.mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (736 + t) S.mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 1 (744 + t) S.mem = some (.load 0 32 8, t)) ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 64) ∨ (w.r = 1 ∧ 728 ≤ w.off ∧ w.off + w.n ≤ 752)) := by
  decide +kernel

public theorem exit_b6 : exec b6 (after b3 outS) =
    some (after b6 (after b3 outS), .ret (.load 0 80 8)) :=
  run_b6.trans (by rw [after_eq run_b6])

public theorem ok_b6 : let S := after b6 (after b3 outS)
    EpiOk F slots S = true ∧ S.mem = [] ∧ S.reg .rax = some (.lit 0) := by
  decide +kernel

end NativeRustcVmX64.Layout.ReadOod
