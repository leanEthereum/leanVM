module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Code.Vm.Evaluate
public meta import NativeRustcVmArm.Code.Vm.Evaluate
public meta import NativeRustcVmArm.Arrays.Common

/-! Symbolic block certificates for `evaluate`'s outer term loop and inner halfword loop. -/

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate NativeRustcVmArm.Arrays

@[expose] public section

/-- The prologue's frame before and after the SP adjustment. -/
def entryS : SState := init [(96, true)] (.ptr 0 96)
def exitS : SState := init [(96, true)] (.ptr 0 0)

/-- `b3` computes the term's address, then reads its degree and coefficient. -/
def b3a : List Directive := b3.take 2
def b3b : List Directive := b3.drop 2
def termS : SState := init [(24, false)] .sp [(.X8, .ptr 0 0)]

/-- `b5` computes the row element's address, then loads and multiplies it. -/
def b5a : List Directive := b5.take 2
def b5b : List Directive := b5.drop 2
abbrev elemS : SState := ldS .X8 0

/-- `b7`'s halfword load advances X29 to the next column. -/
def colS : SState := init [(2, false)] .sp [(.X29, .ptr 0 0)]

def regsS : SState := init [] .sp

def slots : List (Nat × XReg) :=
  [(0, .X29), (8, .X30), (16, .X28), (24, .X27), (32, .X26), (40, .X25),
    (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

/-- Outer loop registers, with the current product and inner loop registers listed separately. -/
def outer : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27]
def productRegs : List XReg := [.X0, .X1] ++ outer
def keepL : List XReg := productRegs ++ [.X28, .X29]

def keepR (S₀ S : SState) (rs : List XReg) : Bool :=
  rs.all fun r ↦ (S₀.reg r).isSome && S.reg r == S₀.reg r

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 regsS
sym_block run_b3a := exec b3a regsS
sym_block run_b3b := exec b3b termS
sym_block run_b4 := exec b4 regsS
sym_block run_b5a := exec b5a regsS
sym_block run_b5b := exec b5b elemS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 colS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 (after b0 entryS)
sym_block run_b12 := exec b12 exitS

public theorem b1_frame : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false →
      (after b1 (after b0 entryS)).reg r = some (.reg r)) := by decide +kernel
public theorem b11_frame : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b11 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b11 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false →
      (after b11 (after b0 entryS)).reg r = some (.reg r)) := by decide +kernel

public theorem b2_keep : keepR regsS (after b2 regsS) [.X19, .X21, .X22, .X23, .X26, .X27] = true := by decide +kernel
public theorem b3a_keep : keepR regsS (after b3a regsS) outer = true := by decide +kernel
public theorem b3b_keep : keepR termS (after b3b termS) outer = true := by decide +kernel
public theorem b4_keep : keepR regsS (after b4 regsS) productRegs = true := by decide +kernel
public theorem b5a_keep : keepR regsS (after b5a regsS) keepL = true := by decide +kernel
public theorem b5b_keep : keepR elemS (after b5b elemS) keepL = true := by decide +kernel
public theorem b6_keep : keepR regsS (after b6 regsS) (productRegs ++ [.X29]) = true := by decide +kernel
public theorem b7_keep : keepR colS (after b7 colS) (productRegs ++ [.X28]) = true := by decide +kernel
public theorem b8_keep : keepR regsS (after b8 regsS) keepL = true := by decide +kernel
public theorem b9_keep : keepR regsS (after b9 regsS) (productRegs ++ [.X29]) = true := by decide +kernel
public theorem b10_keep : keepR regsS (after b10 regsS) productRegs = true := by decide +kernel

public theorem b2_keeps : keepsAll regsS (after b2 regsS) keptRegs = true := by decide +kernel
public theorem b3a_keeps : keepsAll regsS (after b3a regsS) keptRegs = true := by decide +kernel
public theorem b3b_keeps : keepsAll termS (after b3b termS) keptRegs = true := by decide +kernel
public theorem b4_keeps : keepsAll regsS (after b4 regsS) keptRegs = true := by decide +kernel
public theorem b5a_keeps : keepsAll regsS (after b5a regsS) keptRegs = true := by decide +kernel
public theorem b5b_keeps : keepsAll elemS (after b5b elemS) keptRegs = true := by decide +kernel
public theorem b6_keeps : keepsAll regsS (after b6 regsS) keptRegs = true := by decide +kernel
public theorem b7_keeps : keepsAll colS (after b7 colS) keptRegs = true := by decide +kernel
public theorem b8_keeps : keepsAll regsS (after b8 regsS) keptRegs = true := by decide +kernel
public theorem b9_keeps : keepsAll regsS (after b9 regsS) keptRegs = true := by decide +kernel
public theorem b10_keeps : keepsAll regsS (after b10 regsS) keptRegs = true := by decide +kernel

public theorem b12_restores : restores slots 96 (after b12 exitS) = true ∧ (after b12 exitS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Layout.Evaluate
