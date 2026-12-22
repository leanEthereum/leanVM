module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddTerm
public meta import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddTerm
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `FormBuf::add_term`'s blocks, run by the symbolic executor

`b0` saves its registers and checks the buffer count. `b1` and `b2` initialize the search, which
checks the degree (`b4`) and compares matching terms' column lists (`b5`–`b8`). `b9` adds the
coefficient if found; otherwise `b10` and `b11` handle a full buffer and `b12`–`b14` append.
-/

namespace NativeRustcVmArm.Layout.FormBufAddTerm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FormBufAddTerm

@[expose] public section

/-- The prologue's frame, the buffer count and the degree of the input term. -/
def entryS : SState := init [(96, true), (8, false), (2, false)] (.ptr 0 96)
  [(.X0, .ptr 1 0), (.X1, .ptr 2 0)]
/-- At `.L4`: the current degree halfword (`X12`). -/
def headS : SState := init [(2, false)] .sp [(.X12, .ptr 0 0)]
/-- No memory. -/
def regsS : SState := init [] .sp
/-- The two columns currently compared. -/
def cmpS : SState := init [(2, false), (2, false)] .sp [(.X13, .ptr 0 0), (.X15, .ptr 1 0)]
/-- The epilogue's saved registers. -/
def slots : List (Nat × XReg) :=
  [(32, .X30), (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]
/-- The frame, current term, and new coefficient, for a successful lookup. -/
def foundS : SState := init [(96, true), (32, false), (24, false)] (.ptr 0 0)
  [(.X8, .ptr 1 0), (.X2, .ptr 2 0)]
/-- The frame and the input term prefix, for the first copy. -/
def appendS : SState := init [(96, true), (6, false)] (.ptr 0 0) [(.X1, .ptr 1 0)]
/-- The frame and the output term, for the second copy. -/
def placeS : SState := init [(96, true), (32, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
/-- The frame and count word, for the final increment. -/
def countS : SState := init [(96, true), (8, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]
/-- The frame alone, for failure. -/
def exitS : SState := init [(96, true)] (.ptr 0 0)

/-- The undecremented arguments during the scan. -/
def args : List XReg := [.X0, .X1, .X2]

/-- `S` keeps `S₀`'s SP, callee-saved registers and `args`, and writes nothing. -/
def ok (S₀ S : SState) : Bool :=
  keeps S₀ S && args.all (fun r ↦ (S₀.reg r).isSome && S.reg r == S₀.reg r) && S.mem.isEmpty

end

set_option Elab.async false

@[expose] public def degreeS : SState := init [(2, false)] .sp [(.X1, .ptr 0 0)]

sym_block run_b0 := exec b0 entryS
sym_block run_b11 := exec b11 exitS
sym_block run_b1 := exec b1 degreeS
sym_block run_b2 := exec b2 regsS
sym_block run_b4 := exec b4 headS
sym_block run_b3 := exec b3 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 cmpS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 foundS
sym_block run_b10 := exec b10 regsS
sym_block run_b12 := exec b12 appendS
sym_block run_b13 := exec b13 placeS
sym_block run_b14 := exec b14 countS


public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ r ∈ Arrays.calleeRegs, Arrays.inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) :=
  by native_decide
public theorem b1_ok :
    Arrays.keepsAll degreeS { after b1 degreeS with mem := [] }
      (Arrays.calleeRegs.filter fun r ↦ !Arrays.inSlots slots r) = true ∧
    (after b1 degreeS).mem = [] ∧
    args.all (fun r ↦ (degreeS.reg r).isSome && (after b1 degreeS).reg r == degreeS.reg r) = true :=
  by native_decide
public theorem b2_ok : ok regsS (after b2 regsS) = true := by native_decide
public theorem b4_ok : ok headS (after b4 headS) = true := by native_decide
public theorem b3_ok : ok regsS (after b3 regsS) = true := by native_decide
public theorem b5_ok : ok regsS (after b5 regsS) = true := by native_decide
public theorem b6_ok : ok regsS (after b6 regsS) = true := by native_decide
public theorem b7_ok : ok cmpS (after b7 cmpS) = true := by native_decide
public theorem b8_ok : ok regsS (after b8 regsS) = true := by native_decide
public theorem b10_ok : ok regsS (after b10 regsS) = true := by native_decide
public theorem b11_restores : Arrays.restores slots 96 (after b11 exitS) = true ∧
    (after b11 exitS).mem = [] := by native_decide

/-- Found: only the coefficient changes, and all saved registers are restored. -/
public theorem b9_restores : Arrays.restores slots 96 (after b9 foundS) = true ∧
    (∀ w ∈ (after b9 foundS).mem, w.r = 1 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32) := by native_decide
public theorem b9_coeff : ∀ o ∈ [8, 16, 24], ∀ i < 8, findWrite 1 (o + i) (after b9 foundS).mem =
    some (.bin .eor .W64 (.load 2 (o - 8) 8) (.load 1 o 8), i) := by native_decide

/-- The append writes the three prefix halfwords before copying the packed coefficient. -/
public theorem b13_prefix : ∀ w ∈ (after b13 placeS).mem, w.r = 1 ∧ w.off + w.n ≤ 6 := by native_decide
public theorem b13_words :
    (∀ i < 2, findWrite 1 (0 + i) (after b13 placeS).mem = some (.reg .X21, i)) ∧
    (∀ i < 2, findWrite 1 (2 + i) (after b13 placeS).mem = some (.reg .X22, i)) ∧
    (∀ i < 2, findWrite 1 (4 + i) (after b13 placeS).mem = some (.reg .X23, i)) := by native_decide
public theorem b14_facts : Arrays.restores slots 96 (after b14 countS) = true ∧
    (∀ w ∈ (after b14 countS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b14 countS).mem =
      some (.bin .add .W64 (.reg .X19) (.lit 1), i)) := by native_decide

end NativeRustcVmArm.Layout.FormBufAddTerm
