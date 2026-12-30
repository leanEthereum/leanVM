module

public import NativeRustcVmArm.Transcript.LeWord
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf
public meta import NativeRustcVmArm.Transcript.LeWord

/-!
# `Rows::leaf`'s blocks, run by the symbolic executor (AArch64)

A leaf with no frame; X0 the `Rows`, X1 the position, X2 the output. The blocks the found path
and the search take (the others fill the output with zeros where a leaf is missing, which the
`Rows`' bytes rule out):

- `rowsS`, region 0 the `Rows` (40 bytes): `b0` (the positions' count, none?), `b1` (the
  positions' address, X11 = `8 n`, X8 = `0`, X10 = `-8`), `b5` (the width X1, above `64`?),
  `b7` (the leaf's end, never short);
- `scanS` at `b2`, region 0 position `j` (`scanAddr`): against X1;
- `regS`, registers only: `b3` (the next position), `b6` (width `0`?), `b12` (the bytes left
  against the width), `b23` (`i` against the width), `b10`, `b11`, `b29` (the returns);
- `rowsS` at `b21`: the leaf's first byte, X10;
- `copyS` at `b22`: region 0 the leaf's word (`srcAddr`), region 1 output word `i` (`outAddr`).
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RowsLeaf NativeRustcVmArm.Transcript

@[expose] public section

def rowsS : SState := init [(40, false)] .sp [(.X0, .ptr 0 0)]
def regS : SState := init [] .sp

/-- Position `j`'s address, `X9 + 8 X8`. -/
def scanAddr : Sym := .bin .add .W64 (.reg .X9) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X8))
def scanS : SState := init [(8, false)] .sp (aliases := [(scanAddr, (0, 0))])

/-- Output word `i`'s address, `X2 + X8`. -/
def outAddr : Sym := .bin .add .W64 (.reg .X2) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg .X8))
/-- The leaf's word, `X10 + X8`. -/
def srcAddr : Sym := .bin .add .W64 (.reg .X10) (.reg .X8)
def copyS : SState :=
  init [(8, false), (8, false)] .sp (aliases := [(srcAddr, (0, 0)), (outAddr, (1, 0))])

/-- The registers `rs` kept. -/
def Keep (S : SState) (rs : List XReg) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

instance (S : SState) (rs : List XReg) : Decidable (Keep S rs) := by unfold Keep; infer_instance

/-- What every block keeps: SP and the callee-saved registers, X30. -/
def Ok (S S' : SState) : Prop := keeps S S' = true ∧ S'.reg .X30 = some (.reg .X30)

instance (S S' : SState) : Decidable (Ok S S') := by unfold Ok; infer_instance

/-- `8 x` (`lsl #3`). -/
def x8 (x : Sym) : Sym := .un (.ubfm 61 60) .W64 x

/-- The bytes of the leaves before leaf `X8`, `X8 · 8 X1`. -/
def kr : Sym := .bin .mul .W64 (.reg .X8) (x8 (.reg .X1))

/-- The overflow flag of `b7`, set when the leaf fits. -/
def fitS : Sym :=
  .bin .bic .W32 (.ite (.cmp .ult .W64 (.load 0 8 8) kr) (.lit 0) (.lit 1))
    (.un .trunc .W32 (.ite (.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 (.reg .X8) (x8 (.reg .X1))))
      (.lit 0) (.lit 1)))

end

set_option Elab.async false

sym_block run_b0 := exec b0 rowsS
sym_block run_b1 := exec b1 rowsS
sym_block run_b2 := exec b2 scanS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 rowsS
sym_block run_b6 := exec b6 regS
sym_block run_b7 := exec b7 rowsS
sym_block run_b12 := exec b12 regS
sym_block run_b21 := exec b21 rowsS
sym_block run_b22 := exec b22 copyS
sym_block run_b23 := exec b23 regS
sym_block run_b10 := exec b10 regS
sym_block run_b11 := exec b11 (after b10 regS)
sym_block run_b11r := exec b11 regS
sym_block run_b29 := exec b29 regS

public theorem ok_b0 : Ok rowsS (after b0 rowsS) ∧ (after b0 rowsS).mem = [] ∧
    (after b0 rowsS).reg .X10 = some (.load 0 24 8) ∧ Keep (after b0 rowsS) [.X1, .X2] := by
  decide +kernel
public theorem ok_b1 : Ok rowsS (after b1 rowsS) ∧ (after b1 rowsS).mem = [] ∧
    (after b1 rowsS).reg .X9 = some (.load 0 16 8) ∧
    (after b1 rowsS).reg .X11 = some (x8 (.reg .X10)) ∧ (after b1 rowsS).reg .X8 = some (.lit 0) ∧
    (after b1 rowsS).reg .X10 = some (.lit (2 ^ 64 - 8)) ∧
    (after b1 rowsS).reg .X0 = some (.ptr 0 0) ∧ Keep (after b1 rowsS) [.X1, .X2] := by
  decide +kernel
public theorem ok_b2 : Ok scanS (after b2 scanS) ∧ (after b2 scanS).mem = [] ∧
    Keep (after b2 scanS) [.X0, .X1, .X2, .X8, .X9, .X10, .X11] := by
  decide +kernel
public theorem ok_b3 : Ok regS (after b3 regS) ∧ (after b3 regS).mem = [] ∧
    (after b3 regS).reg .X10 = some (.bin .sub .W64 (.reg .X10) (.lit 8)) ∧
    (after b3 regS).reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 1)) ∧
    Keep (after b3 regS) [.X0, .X1, .X2, .X9, .X11] := by
  decide +kernel
public theorem ok_b4 : Ok regS (after b4 regS) ∧ (after b4 regS).mem = [] := by decide +kernel
public theorem ok_b5 : Ok rowsS (after b5 rowsS) ∧ (after b5 rowsS).mem = [] ∧
    (after b5 rowsS).reg .X1 = some (.load 0 32 8) ∧ (after b5 rowsS).reg .X0 = some (.ptr 0 0) ∧
    Keep (after b5 rowsS) [.X2, .X8, .X10] := by
  decide +kernel
public theorem ok_b6 : Ok regS (after b6 regS) ∧ (after b6 regS).mem = [] ∧
    Keep (after b6 regS) [.X0, .X1, .X2, .X8, .X10] := by
  decide +kernel
public theorem ok_b7 : Ok rowsS (after b7 rowsS) ∧ (after b7 rowsS).mem = [] ∧
    (after b7 rowsS).reg .X9 = some (x8 (.reg .X1)) ∧
    (after b7 rowsS).reg .X12 = some (.bin .sub .W64 (.load 0 8 8) kr) ∧
    (after b7 rowsS).reg .X11 = some (.load 0 8 8) ∧ (after b7 rowsS).reg .X0 = some (.ptr 0 0) ∧
    Keep (after b7 rowsS) [.X1, .X2, .X10] := by
  decide +kernel
public theorem ok_b12 : Ok regS (after b12 regS) ∧ (after b12 regS).mem = [] ∧
    Keep (after b12 regS) [.X0, .X1, .X2, .X9, .X10, .X11] := by
  decide +kernel
public theorem ok_b21 : Ok rowsS (after b21 rowsS) ∧ (after b21 rowsS).mem = [] ∧
    (after b21 rowsS).reg .X0 = some (.lit 1) ∧ (after b21 rowsS).reg .X8 = some (.lit 0) ∧
    (after b21 rowsS).reg .X10 = some (.bin .add .W64 (.bin .mul .W64 (.reg .X1) (.reg .X10))
      (.bin .add .W64 (.load 0 0 8) (.reg .X11))) ∧
    Keep (after b21 rowsS) [.X1, .X2, .X9] := by
  decide +kernel
public theorem ok_b22 : Ok copyS (after b22 copyS) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b22 copyS).mem = some (le8 0 0, t)) ∧
    (∀ w ∈ (after b22 copyS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (after b22 copyS).reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 8)) ∧
    Keep (after b22 copyS) [.X0, .X1, .X2, .X9, .X10] := by
  decide +kernel
public theorem ok_b23 : Ok regS (after b23 regS) ∧ (after b23 regS).mem = [] ∧
    Keep (after b23 regS) [.X0, .X1, .X2, .X8, .X9, .X10] := by
  decide +kernel
public theorem ok_b10 : Ok regS (after b11 (after b10 regS)) ∧ (after b11 (after b10 regS)).mem = [] ∧
    (after b11 (after b10 regS)).reg .X0 = some (.lit 0) := by decide +kernel
public theorem ok_b11 : Ok regS (after b11 regS) ∧ (after b11 regS).mem = [] ∧
    Keep (after b11 regS) [.X0, .X1] := by decide +kernel
public theorem ok_b29 : Ok regS (after b29 regS) ∧ (after b29 regS).mem = [] ∧
    (after b29 regS).reg .X0 = some (.lit 1) ∧ Keep (after b29 regS) [.X1] := by decide +kernel

public theorem exit_b0 : exec b0 rowsS = some (after b0 rowsS,
    .cond (.cmp .eq .W64 (.load 0 24 8) (.lit 0)) NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b0.trans (by rw [after_eq run_b0])

public theorem exit_b1 : exec b1 rowsS = some (after b1 rowsS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem exit_b2 : exec b2 scanS = some (after b2 scanS,
    .cond (.cmp .eq .W64 (.load 0 0 8) (.reg .X1)) NativeRustcVmArm.Vm.RowsLeaf.label_4) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem exit_b3 : exec b3 regS = some (after b3 regS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.reg .X11)
      (.bin .sub .W64 (.reg .X10) (.lit 8))) (.lit 8)) (.lit 0)).not
      NativeRustcVmArm.Vm.RowsLeaf.label_2) :=
  run_b3.trans (by rw [after_eq run_b3])

public theorem exit_b4 : exec b4 regS = some (after b4 regS, .jump NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b4.trans (by rw [after_eq run_b4])

public theorem exit_b5 : exec b5 rowsS = some (after b5 rowsS,
    .cond ((SBool.cmp .ult .W64 (.load 0 32 8) (.lit 64)).not.and
      (SBool.cmp .eq .W64 (.load 0 32 8) (.lit 64)).not) NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b5.trans (by rw [after_eq run_b5])

public theorem exit_b6 : exec b6 regS = some (after b6 regS,
    .cond (.cmp .eq .W64 (.reg .X1) (.lit 0)) NativeRustcVmArm.Vm.RowsLeaf.label_26) :=
  run_b6.trans (by rw [after_eq run_b6])

public theorem exit_b7 : exec b7 rowsS = some (after b7 rowsS,
    .cond (.bit .W32 fitS 0) NativeRustcVmArm.Vm.RowsLeaf.label_11) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)

public theorem exit_b12 : exec b12 regS = some (after b12 regS,
    .cond (SBool.cmp .ult .W64 (.reg .X12) (.reg .X9)).not NativeRustcVmArm.Vm.RowsLeaf.label_19) :=
  run_b12.trans (by rw [after_eq run_b12])

public theorem exit_b21 : exec b21 rowsS = some (after b21 rowsS,
    .jump NativeRustcVmArm.Vm.RowsLeaf.label_21) :=
  run_b21.trans (by rw [after_eq run_b21])

public theorem exit_b22 : exec b22 copyS = some (after b22 copyS,
    .cond (.cmp .eq .W64 (.reg .X9) (.bin .add .W64 (.reg .X8) (.lit 8)))
      NativeRustcVmArm.Vm.RowsLeaf.label_10) :=
  run_b22.trans (by rw [after_eq run_b22])

public theorem exit_b23 : exec b23 regS = some (after b23 regS,
    .cond ((SBool.cmp .ult .W64 (.reg .X9) (.reg .X8)).not.and
      (SBool.cmp .eq .W64 (.reg .X9) (.reg .X8)).not) NativeRustcVmArm.Vm.RowsLeaf.label_20) :=
  run_b23.trans (by rw [after_eq run_b23])

public theorem exit_b29 : exec b29 regS = some (after b29 regS, .ret) :=
  run_b29.trans (by rw [after_eq run_b29])

end NativeRustcVmArm.Sumcheck.RowsLeaf
