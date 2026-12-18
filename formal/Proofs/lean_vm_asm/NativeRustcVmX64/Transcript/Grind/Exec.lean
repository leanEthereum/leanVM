module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Transcript.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateGrind

@[expose] public section

/-- The nonce option starts at offset 40; the borrowed argument to `absorb_nonce` at offset 16. -/
def slots : Slots := [(72, .rbx)]
def entryS : SState := init [88] [(.rsp, .ptr 0 80)]
def bodyS : SState := init [88] [(.rsp, .ptr 0 8)]

def shifted : Sym := .bin .shl .W64 (.reg .rax) (.lit 47)
def okSym : Sym := .bin .merge .W8 shifted
  (.ite (.cmp .eq .W64 shifted (.lit 0)) (.lit 1) (.lit 0))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 (after b1 bodyS)
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 (after b1 bodyS)

public theorem ok_b0 : ProOk 80 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 40) ∧
    (after b0 entryS).reg .rsi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) := by decide +kernel

public theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS,
    .cond (.cmp .eq .W8 (.load 0 40 1) (.lit 0)) NativeRustcVmX64.Vm.TStateGrind.label_2) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem ok_b2 : MidOk 80 0 slots (after b2 (after b1 bodyS)) = true ∧
    (∀ w ∈ (after b2 (after b1 bodyS)).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b2 (after b1 bodyS)).reg .rdi = some (.reg .rbx) ∧
    (after b2 (after b1 bodyS)).reg .rsi = some (.ptr 0 16) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b2 (after b1 bodyS)).mem = some (.load 0 48 8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b2 (after b1 bodyS)).mem = some (.load 0 56 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b2 (after b1 bodyS)).mem = some (.load 0 64 8, i)) := by decide +kernel

public theorem end_b3 : EpiOk 80 slots (after b3 bodyS) = true ∧ (after b3 bodyS).mem = [] ∧
    (after b3 bodyS).reg .rax = some okSym := by decide +kernel

public theorem end_b4 : EpiOk 80 slots (after b4 (after b1 bodyS)) = true ∧ (after b4 (after b1 bodyS)).mem = [] ∧
    (after b4 (after b1 bodyS)).reg .rax = some (.lit 0) := by decide +kernel

end NativeRustcVmX64.Transcript.Grind
