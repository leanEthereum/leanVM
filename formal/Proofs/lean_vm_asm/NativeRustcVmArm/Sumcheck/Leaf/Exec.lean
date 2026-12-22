module

public import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakF.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Transcript.FrameRun
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Frame blocks of `keccak256_words` at the query-opening call site. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

/-- The state occupies bytes `56` to `255`, immediately below these saved registers. -/
def slots : Slots :=
  [(256, .X29), (264, .X30), (272, .X28), (280, .X27), (288, .X26), (296, .X25),
   (304, .X24), (312, .X23), (320, .X22), (328, .X21), (336, .X20), (344, .X19)]

def entryS : SState := init [(352, true)] (.ptr 0 352)
/-- Padding: compute the lane and mask, set its `1` byte, set the final rate bit and call. -/
def padInit : List Directive := b154.take 13
def padOne : List Directive := (b154.drop 13).take 3
def padCall : List Directive := b154.drop 16

def padAddr : Sym := .bin .add .W64 (.reg .X11)
  (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X8))
def oneS : SState := init [(8, false)] .sp (aliases := [(padAddr, (0, 0))])

def rowsS : SState := init [(352, true), (48, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]
def frameS : SState := init [(352, true)] (.ptr 0 0)
/-- The remainder of the byte count divided by the rate, using rustc's reciprocal. -/
def padRem (x : Sym) : Sym := .bin .sub .W64 x (.bin .mul .W64
  (.un (.ubfm 7 63) .W64 (.bin .umulh .W64 x (.lit 17361641481138401521))) (.lit 136))
def padOffset (x : Sym) : Sym := .bin .and .W64 (padRem x) (.lit 248)
def padMask (x : Sym) : Sym :=
  .bin .lslv .W64 (.lit 1) (.un (.ubfm 61 2) .W64 (padRem x))

def oneValue : Sym := .bin .eor .W64 (.load 0 0 8) (.reg .X9)
def highValue : Sym := .bin .eor .W64 (.load 0 184 8) (.lit 9223372036854775808)

def outS : SState := init [(352, true), (32, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_padInit := exec padInit frameS
sym_block run_padOne := exec padOne oneS
sym_block run_padCall := exec padCall frameS
sym_block run_b0 := exec b0 entryS
sym_block run_b155 := exec b155 outS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmArm.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

public theorem ok_b0 : ProOk slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 256 ≤ w.off ∧ w.off + w.n ≤ 352) ∧
    (after b0 entryS).reg .X0 = some (.ptr 0 56) ∧ (after b0 entryS).reg .X1 = some (.lit 0) ∧
    (after b0 entryS).reg .X2 = some (.lit 200) ∧ (after b0 entryS).reg .X20 = some (.reg .X0) ∧
    (after b0 entryS).reg .X21 = some (.reg .X1) ∧ (after b0 entryS).reg .X22 = some (.reg .X4) ∧
    (after b0 entryS).reg .X23 = some (.reg .X3) ∧ (after b0 entryS).reg .X29 = some (.reg .X2) := by
  decide +kernel

public theorem exit_b155 : exec b155 outS = some (after b155 outS, .ret) :=
  run_b155.trans (by rw [after_eq run_b155])

public theorem ok_b155 : EpiOk 352 slots (after b155 outS) = true ∧
    (∀ w ∈ (after b155 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 4, ∀ t < 8, findWrite 1 (8 * i + t) (after b155 outS).mem =
      some (.load 0 (56 + 8 * i) 8, t)) ∧
    (after b155 outS).reg .X30 = some (.load 0 264 8) := by
  decide +kernel

public theorem exit_padInit : exec padInit frameS = some (after padInit frameS, .fall) :=
  run_padInit.trans (by rw [after_eq run_padInit])

public theorem ok_padInit : MidOk slots (after padInit frameS) = true ∧
    (after padInit frameS).mem = [] ∧
    (after padInit frameS).reg .X0 = some (.ptr 0 56) ∧
    (after padInit frameS).reg .X8 = some (padOffset (.reg .X29)) ∧
    (after padInit frameS).reg .X9 = some (padMask (.reg .X29)) ∧
    (after padInit frameS).reg .X11 = some (.ptr 0 56) ∧
    (after padInit frameS).reg .X20 = some (.reg .X20) := by
  decide +kernel

public theorem exit_padOne : exec padOne oneS = some (after padOne oneS, .fall) :=
  run_padOne.trans (by rw [after_eq run_padOne])

public theorem ok_padOne : keeps oneS (after padOne oneS) = true ∧
    (∀ t < 8, findWrite 0 (0 + t) (after padOne oneS).mem = some (oneValue, t)) ∧
    (∀ w ∈ (after padOne oneS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after padOne oneS).reg .X0 = some (.reg .X0) ∧
    (after padOne oneS).reg .X20 = some (.reg .X20) := by
  decide +kernel

public theorem exit_padCall : exec padCall frameS =
    some (after padCall frameS, .call NativeRustcVmArm.Vm.KeccakF.entryLabel) :=
  run_padCall.trans (by rw [after_eq run_padCall])

public theorem ok_padCall : MidOk slots (after padCall frameS) = true ∧
    (∀ t < 8, findWrite 0 (184 + t) (after padCall frameS).mem = some (highValue, t)) ∧
    (∀ w ∈ (after padCall frameS).mem, w.r = 0 ∧ 184 ≤ w.off ∧ w.off + w.n ≤ 192) ∧
    (after padCall frameS).reg .X0 = some (.reg .X0) ∧
    (after padCall frameS).reg .X20 = some (.reg .X20) := by
  decide +kernel

end NativeRustcVmArm.Sumcheck.Leaf
