module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Transcript.ReadScalars.Count
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Transcript.ReadScalars.Count

/-!
# `TState::sample_challenges`'s blocks, run by the symbolic executor (x86-64)

The 80-byte frame holds `squeeze`'s 24-byte output at offset 16. RBX is the
output base; R13 and R12 track the byte offset and limit. The store block
uses the computed cursor as an alias for the output region.
-/

namespace NativeRustcVmX64.Transcript.SampleChallenges

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateSampleChallenges

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(72, .r15), (64, .r14), (56, .r13), (48, .r12), (40, .rbx)]

def entryS : SState := init [88] [(.rsp, .ptr 0 80)]
def S0 : SState := after b0 entryS
def callS : SState := init [88] [(.rsp, .ptr 0 8), (.r15, .ptr 0 16)]
def outAddr : Sym := .bin .add .W64 (.reg .rbx) (.reg .r13)
def storeS : SState := init [88, 24] [(.rsp, .ptr 0 8)] (aliases := [(outAddr, (1, 0))])
def doneS : SState := init [88] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b5a := exec b5 S0
sym_block run_b1 := exec b1 S0
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 storeS
sym_block run_b4 := exec b4 doneS
sym_block run_b5 := exec b5 (after b4 doneS)

public theorem exit_b0 : exec b0 entryS = some (S0, .cond
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))
    NativeRustcVmX64.Vm.TStateSampleChallenges.label_4) :=
  run_b0.trans (by rw [show S0 = _ from after_eq run_b0])
public theorem ok_b5a : keeps entryS (after b5 S0) = true ∧ (after b5 S0).mem = [] ∧
    (after b5 S0).reg .rsp = some (.ptr 0 88) := by
  native_decide
public theorem exit_b5a : exec b5 S0 = some (after b5 S0, .ret (.load 0 80 8)) :=
  run_b5a.trans (by rw [after_eq run_b5a])
public theorem ok_b1 : ProOk 80 8 slots (after b1 S0) = true ∧
    (∀ w ∈ (after b1 S0).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (after b1 S0).reg .r14 = some (.reg .rdi) ∧ (after b1 S0).reg .rbx = some (.reg .rsi) ∧
    (after b1 S0).reg .r12 = some BulkCount.initial ∧ (after b1 S0).reg .r13 = some (.lit 0) ∧
    (after b1 S0).reg .r15 = some (.ptr 0 16) := by
  native_decide
public theorem ok_b2 : MidOk 80 0 slots (after b2 callS) = true ∧
    (∀ w ∈ (after b2 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 callS).reg .rdi = some (.ptr 0 16) ∧ (after b2 callS).reg .rsi = some (.reg .r14) ∧
    (after b2 callS).reg .r14 = some (.reg .r14) ∧ (after b2 callS).reg .rbx = some (.reg .rbx) ∧
    (after b2 callS).reg .r12 = some (.reg .r12) ∧ (after b2 callS).reg .r13 = some (.reg .r13) ∧
    (after b2 callS).reg .r15 = some (.ptr 0 16) := by
  native_decide
public theorem exit_b3 : exec b3 storeS = some (after b3 storeS,
    .cond (BulkCount.more .r12 .r13) NativeRustcVmX64.Vm.TStateSampleChallenges.label_2) :=
  run_b3.trans (by rw [after_eq run_b3, BulkCount.more, BulkCount.next])
public theorem ok_b3 : MidOk 80 8 slots (after b3 storeS) = true ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b3 storeS).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b3 storeS).mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b3 storeS).mem = some (.load 0 32 8, t)) ∧
    (∀ w ∈ (after b3 storeS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (after b3 storeS).reg .r14 = some (.reg .r14) ∧ (after b3 storeS).reg .rbx = some (.reg .rbx) ∧
    (after b3 storeS).reg .r12 = some (.reg .r12) ∧ (after b3 storeS).reg .r13 = some (BulkCount.next .r13) ∧
    (after b3 storeS).reg .r15 = some (.reg .r15) := by
  native_decide
public theorem ok_end : EpiOk 80 slots (after b5 (after b4 doneS)) = true ∧
    (after b5 (after b4 doneS)).mem = [] := by
  native_decide
public theorem exit_end : exec b5 (after b4 doneS) =
    some (after b5 (after b4 doneS), .ret (.load 0 80 8)) :=
  run_b5.trans (by rw [after_eq run_b5])

end NativeRustcVmX64.Transcript.SampleChallenges
