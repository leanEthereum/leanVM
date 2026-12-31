module

public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.SelectorPoint
public meta import Bridge.NativeRustcVmArm.Code.Vm.SelectorPoint
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `selector_point`'s blocks, run by the symbolic executor

- `regsS`, registers only: the tests and set-ups (`b0`-`b3`, `b5`, `b6`), the return (`b8`);
- `loopS`, the unrolled loop (`b4`, four entries a turn): region 0 their 96 bytes, X13 their
  address plus `48`;
- `tailS`, the tail loop (`b7`): region 0 the entry, X8 its address.

An entry's low limb is `selBit idx cmp`: bit `idx` of X0, zero when `cmp > 63` (`csel … hi`).
-/

namespace NativeRustcVmArm.Arrays.SelectorPoint

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SelectorPoint

@[expose] public section

/-- Registers only. -/
def regsS : SState := init [] .sp
/-- The unrolled loop: region 0 four entries, X13 their address plus `32`. -/
def loopS : SState := init [(96, false)] .sp [(.X13, .ptr 0 48)]
/-- The tail loop: region 0 the entry, X8 its address. -/
def tailS : SState := init [(24, false)] .sp [(.X8, .ptr 0 0)]

/-- Bit `idx` of X0, `0` when `cmp > 63`. -/
def selBit (idx cmp : Sym) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 cmp (.lit 63))) (.not (.cmp .eq .W64 cmp (.lit 63)))) (.lit 0)
    (.bin .and .W64 (.bin .lsrv .W64 (.reg .X0) idx) (.lit 1))

/-- The registers every block keeps. -/
def keptRegs : List XReg := calleeRegs ++ [.X0, .X1, .X2, .X30]

/-- An entry written at `o` of region 0: `v`, then two zero limbs. -/
def EntryW (S : SState) (o : Nat) (v : Sym) : Bool :=
  (List.range 8).all (fun i ↦ findWrite 0 (o + i) S.mem == some (v, i)) &&
    (List.range 8).all (fun i ↦ findWrite 0 (o + 8 + i) S.mem == some (.lit 0, i)) &&
    (List.range 8).all (fun i ↦ findWrite 0 (o + 16 + i) S.mem == some (.lit 0, i))

/-- The compiler forms a 24-byte stride as a triple followed by `lsl #3`. -/
def size24 (v : Sym) : Sym :=
  .un (.ubfm 61 60) .W64 (.bin .add .W64 v (.un (.shift .LSL 1) .W64 v))

end

set_option Elab.async false

sym_block run_b0 := exec b0 regsS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 loopS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 tailS
sym_block run_b8 := exec b8 regsS

public theorem b0_keeps : keepsAll regsS (after b0 regsS) keptRegs = true := by decide +kernel
public theorem b1_facts : keepsAll regsS (after b1 regsS) keptRegs = true ∧
    (after b1 regsS).reg .X8 =
      some (.bin .sub .W64 (size24 (.reg .X2)) (.lit 24)) ∧
    (after b1 regsS).reg .X9 = some (size24 (.reg .X2)) := by decide +kernel
public theorem b2_facts : keepsAll regsS (after b2 regsS) (.X9 :: keptRegs) = true ∧
    (after b2 regsS).reg .X8 = some (.reg .X1) ∧ (after b2 regsS).reg .X10 = some (.lit 0) := by
  decide +kernel
public theorem b3_keeps : keepsAll regsS (after b3 regsS) (.X9 :: keptRegs) = true := by
  decide +kernel
public theorem b4_facts : keepsAll loopS { after b4 loopS with mem := [] }
      ([.X8, .X10, .X9, .X12] ++ keptRegs) = true ∧
    (∀ w ∈ (after b4 loopS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    EntryW (after b4 loopS) 0 (selBit (.reg .X11) (.reg .X11)) = true ∧
    EntryW (after b4 loopS) 24 (selBit (.bin .add .W64 (.reg .X11) (.lit 1)) (.reg .X11)) = true ∧
    EntryW (after b4 loopS) 48 (selBit (.bin .add .W64 (.reg .X11) (.lit 2)) (.reg .X11)) = true ∧
    EntryW (after b4 loopS) 72 (selBit (.bin .add .W64 (.reg .X11) (.lit 3)) (.reg .X11)) = true ∧
    (after b4 loopS).reg .X11 = some (.bin .add .W64 (.reg .X11) (.lit 4)) ∧
    (after b4 loopS).reg .X13 = some (.ptr 0 144) := by
  decide +kernel
public theorem b5_keeps : keepsAll regsS (after b5 regsS) ([.X8, .X10, .X9] ++ keptRegs) = true := by
  decide +kernel
public theorem b6_facts : keepsAll regsS (after b6 regsS) ([.X8, .X10] ++ keptRegs) = true ∧
    (after b6 regsS).reg .X9 = some (.bin .add .W64 (.reg .X1) (.reg .X9)) := by decide +kernel
public theorem b7_facts : keepsAll tailS { after b7 tailS with mem := [] } (.X9 :: keptRegs) = true ∧
    (∀ w ∈ (after b7 tailS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    EntryW (after b7 tailS) 0 (selBit (.reg .X10) (.reg .X10)) = true ∧
    (after b7 tailS).reg .X8 = some (.ptr 0 24) ∧
    (after b7 tailS).reg .X10 = some (.bin .add .W64 (.reg .X10) (.lit 1)) := by
  decide +kernel
public theorem b8_keeps : keepsAll regsS (after b8 regsS) keptRegs = true := by decide +kernel

end NativeRustcVmArm.Arrays.SelectorPoint
