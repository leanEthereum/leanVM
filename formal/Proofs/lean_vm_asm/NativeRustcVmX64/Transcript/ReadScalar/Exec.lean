module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `TState::read_scalar`'s blocks, run by the symbolic executor (x86-64)

Region 0 contains the 96-byte frame and caller return address; region 1 is the result.
The option from `next_scalar` starts at offset 40 of the frame. On success, the scalar is
copied into a separate argument slot at offset 16, passed by address to `absorb`, then copied
to the result. Both paths store their option tag in the common epilogue.
-/

namespace NativeRustcVmX64.Transcript.ReadScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadScalar

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(88, .r15), (80, .r14), (72, .rbx)]

def entryS : SState := init [104] [(.rsp, .ptr 0 96)]
def tagS : SState := init [104, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def T1 : SState := after b1 tagS
def storeS : SState := init [104, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 tagS
sym_block run_b2 := exec b2 T1
sym_block run_b4 := exec b4 T1
sym_block run_b5n := exec b5 (after b4 T1)
sym_block run_b3 := exec b3 storeS
sym_block run_b5s := exec b5 (after b3 storeS)

public theorem ok_b0 : ProOk 96 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 40) ∧ (after b0 entryS).reg .rsi = some (.reg .rsi) ∧
    (after b0 entryS).reg .r14 = some (.reg .rsi) ∧ (after b0 entryS).reg .rbx = some (.reg .rdi) := by
  decide +kernel
public theorem exit_b1 : exec b1 tagS = some (T1,
    .cond (SBool.cmp .eq .W32 (.load 0 40 4) (.lit 1)).not NativeRustcVmX64.Vm.TStateReadScalar.label_2) :=
  run_b1.trans (by rw [show T1 = _ from after_eq run_b1])
public theorem ok_b2 : MidOk 96 0 slots (after b2 T1) = true ∧
    (∀ w ∈ (after b2 T1).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b2 T1).reg .rdi = some (.reg .r14) ∧ (after b2 T1).reg .rsi = some (.ptr 0 16) ∧
    (after b2 T1).reg .rdx = some (.lit 1) ∧ (after b2 T1).reg .r15 = some (.lit 1) ∧
    (after b2 T1).reg .rbx = some (.ptr 1 0) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b2 T1).mem = some (.load 0 48 8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b2 T1).mem = some (.load 0 56 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b2 T1).mem = some (.load 0 64 8, i)) := by
  decide +kernel
public theorem ok_none : EpiOk 96 slots (after b5 (after b4 T1)) = true ∧
    (∀ t < 8, findWrite 1 t (after b5 (after b4 T1)).mem = some (.lit 0, t)) ∧
    (∀ w ∈ (after b5 (after b4 T1)).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 32) := by
  decide +kernel
public theorem ok_some : EpiOk 96 slots (after b5 (after b3 storeS)) = true ∧
    (∀ t < 8, findWrite 1 t (after b5 (after b3 storeS)).mem = some (.reg .r15, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b5 (after b3 storeS)).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b5 (after b3 storeS)).mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) (after b5 (after b3 storeS)).mem = some (.load 0 32 8, t)) ∧
    (∀ w ∈ (after b5 (after b3 storeS)).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 32) := by
  decide +kernel

end NativeRustcVmX64.Transcript.ReadScalar
