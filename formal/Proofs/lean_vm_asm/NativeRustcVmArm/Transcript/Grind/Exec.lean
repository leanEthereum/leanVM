module

public import NativeRustcVmArm.Transcript.FrameRun
public import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind
public meta import NativeRustcVmArm.Transcript.FrameRun

/-!
# `TState::grind`'s blocks, run by the symbolic executor

The 80-byte frame holds `next_scalar`'s tagged result at offset 8 and its copied nonce
at offset 40. The successful read path calls `absorb_nonce` and tests the low 17 bits of its
return value; the absent nonce returns false.
-/

namespace NativeRustcVmArm.Transcript.Grind

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateGrind

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(64, .X30), (72, .X19)]

def proS : SState := init [(80, true)] (.ptr 0 80)
def tagS : SState := init [(80, true)] (.ptr 0 0)
def callS : SState := init [(80, true)] (.ptr 0 0)
def maskS : SState := init [(80, true)] (.ptr 0 0)
def failS : SState := init [(80, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 proS
sym_block run_b1 := exec b1 tagS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 maskS
sym_block run_b4 := exec b4 failS

/-- The proof-of-work test in X0. -/
@[expose] public def okSym : Sym :=
  .ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .X0) (.lit 131071)) (.lit 0))) (.lit 0) (.lit 1)

public theorem ok_b0 : ProOk slots (after b0 proS) = true ∧
    (∀ w ∈ (after b0 proS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 80) ∧
    (after b0 proS).reg .X0 = some (.ptr 0 8) ∧ (after b0 proS).reg .X1 = some (.reg .X0) ∧
    (after b0 proS).reg .X19 = some (.reg .X0) := by
  decide +kernel
public theorem ok_b1 : MidOk slots (after b1 tagS) = true ∧ (after b1 tagS).mem = [] ∧
    (after b1 tagS).reg .X19 = some (.reg .X19) := by
  decide +kernel
public theorem ok_b2 : MidOk slots (after b2 callS) = true ∧
    (∀ t < 8, findWrite 0 (40 + t) (after b2 callS).mem = some (.load 0 16 8, t)) ∧
    (∀ t < 8, findWrite 0 (48 + t) (after b2 callS).mem = some (.load 0 24 8, t)) ∧
    (∀ t < 8, findWrite 0 (56 + t) (after b2 callS).mem = some (.load 0 32 8, t)) ∧
    (∀ w ∈ (after b2 callS).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 64) ∧
    (after b2 callS).reg .X0 = some (.reg .X19) ∧ (after b2 callS).reg .X1 = some (.ptr 0 40) := by
  decide +kernel
public theorem ok_b3 : EpiOk 80 slots (after b3 maskS) = true ∧ (after b3 maskS).mem = [] ∧
    (after b3 maskS).reg .X0 = some okSym := by
  decide +kernel
public theorem ok_b4 : EpiOk 80 slots (after b4 failS) = true ∧ (after b4 failS).mem = [] ∧
    (after b4 failS).reg .X0 = some (.lit 0) := by
  decide +kernel

end NativeRustcVmArm.Transcript.Grind
