module

public import NativeRustcVmArm.Layout.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate
public meta import Bridge.NativeRustcVmArm.Code.Vm.Evaluate
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Layout.Common

/-! Native certificates for the cubic product and sum loops of `evaluate`. -/

namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate NativeRustcVmArm.Arrays

@[expose] public section

abbrev entryS : SState := init [(192, true)] (.ptr 0 192)
abbrev frameS : SState := init [(192, true)] (.ptr 0 0)
abbrev termS : SState := init [(192, true), (32, false)] (.ptr 0 0) [(.X8, .ptr 1 0)]
abbrev colS : SState := init [(192, true), (2, false)] (.ptr 0 0) [(.X28, .ptr 1 0)]
abbrev elemS : SState := init [(192, true), (24, false)] (.ptr 0 0) [(.X8, .ptr 1 0)]
abbrev outS : SState := init [(192, true), (24, false)] (.ptr 0 0)
  (aliases := [(.load 0 8 8, (1, 0))])

abbrev b3a : List Directive := b3.take 2
abbrev b3b : List Directive := b3.drop 2
abbrev b5a : List Directive := b5.take 2
abbrev b5b : List Directive := b5.drop 2

def slots : List (Nat × XReg) :=
  [(96, .X29), (104, .X30), (112, .X28), (120, .X27), (128, .X26), (136, .X25),
    (144, .X24), (152, .X23), (160, .X22), (168, .X21), (176, .X20), (184, .X19)]

def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

def outer : List XReg := [.X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X29]
def inner : List XReg := [.X19, .X28] ++ outer

def keepR (S T : SState) (rs : List XReg) : Bool :=
  rs.all fun r ↦ (S.reg r).isSome && T.reg r == S.reg r

abbrev localOK (S T : SState) : Prop :=
  keepsAll S {T with mem := []} keptRegs = true ∧
  (∀ w ∈ T.mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
  (∀ w ∈ T.mem, 16 ≤ w.off)

abbrev WordWritten (S : SState) (r b : Nat) (x : Sym) : Prop :=
  ∀ i < 8, findWrite r (b + i) S.mem = some (x, i)

abbrev EWStore (S : SState) (b : Nat) (x y z : Sym) : Prop :=
  WordWritten S 0 b x ∧ WordWritten S 0 (b + 8) y ∧ WordWritten S 0 (b + 16) z

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frameS
sym_block run_b2 := exec b2 frameS
sym_block run_b3a := exec b3a frameS
sym_block run_b3b := exec b3b termS
sym_block run_b4 := exec b4 frameS
sym_block run_b5a := exec b5a frameS
sym_block run_b5b := exec b5b elemS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 colS
sym_block run_b8 := exec b8 frameS
sym_block run_b9 := exec b9 frameS
sym_block run_b10 := exec b10 frameS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 outS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 192 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 192) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) ∧
    WordWritten (after b0 entryS) 0 8 (.reg .X0) := by native_decide

public theorem first_slot : ∀ p ∈ slots, 96 ≤ p.1 ∧ p.1 + 8 ≤ 192 := by native_decide

public theorem b1_ok : localOK frameS (after b1 frameS) := by native_decide
public theorem b2_ok : localOK frameS (after b2 frameS) := by native_decide
public theorem b3a_ok : localOK frameS (after b3a frameS) ∧ keepR frameS (after b3a frameS) outer = true := by native_decide
public theorem b3b_ok : localOK termS (after b3b termS) ∧ keepR termS (after b3b termS) outer = true ∧
    EWStore (after b3b termS) 16 (.load 1 8 8) (.load 1 16 8) (.load 1 24 8) := by native_decide
public theorem b4_ok : localOK frameS (after b4 frameS) ∧ keepR frameS (after b4 frameS) inner = true := by native_decide
public theorem b5a_ok : localOK frameS (after b5a frameS) ∧ keepR frameS (after b5a frameS) inner = true := by native_decide
public theorem b5b_ok : localOK elemS (after b5b elemS) ∧ keepR elemS (after b5b elemS) inner = true ∧
    EWStore (after b5b elemS) 72 (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) ∧
    (∀ i : Fin 24, findWrite 0 (40 + i.val) (after b5b elemS).mem = none) := by native_decide
public theorem b6_ok : localOK frameS (after b6 frameS) ∧ keepR frameS (after b6 frameS) (.X28 :: outer) = true := by native_decide
public theorem b7_ok : localOK colS (after b7 colS) ∧ keepR colS (after b7 colS) (.X19 :: outer) = true ∧
    EWStore (after b7 colS) 40 (.load 0 16 8) (.load 0 24 8) (.load 0 32 8) := by native_decide
public theorem b8_ok : localOK frameS (after b8 frameS) ∧ keepR frameS (after b8 frameS) inner = true ∧
    EWStore (after b8 frameS) 72 (.lit 0) (.lit 0) (.lit 0) ∧
    (∀ i : Fin 24, findWrite 0 (40 + i.val) (after b8 frameS).mem = none) := by native_decide
public theorem b9_ok : localOK frameS (after b9 frameS) ∧ keepR frameS (after b9 frameS) (.X28 :: outer) = true := by native_decide
public theorem b10_ok : localOK frameS (after b10 frameS) ∧ keepR frameS (after b10 frameS) inner = true := by native_decide
public theorem b11_ok : localOK frameS (after b11 frameS) := by native_decide

public theorem b12_ok : restores slots 192 (after b12 outS) = true ∧
    (∀ w ∈ (after b12 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    WordWritten (after b12 outS) 1 0 (.reg .X26) ∧
    WordWritten (after b12 outS) 1 8 (.reg .X25) ∧
    WordWritten (after b12 outS) 1 16 (.reg .X24) := by native_decide

end NativeRustcVmArm.Layout.Evaluate
