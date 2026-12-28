module

public import NativeRustcVmArm.Transcript.LeWord
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf
public meta import NativeRustcVmArm.Transcript.LeWord

/-!
# `Rows::leaf`'s blocks, run by the symbolic executor (AArch64)

A leaf with no frame; X0 the `Rows`, X1 the position, X2 the output. The blocks the found path
and the search take (the others fill the output with zeros where a row is missing, which the
`Rows`' bytes rule out):

- `rowsS`, region 0 the `Rows` (48 bytes): `b0` (the positions' count, none?), `b1` (the
  positions' address, X10 = `8 n`, X8 = `0`), `b5` (the row and the zeros, the width X1, above
  `64`?), `b7`, `b12`, `b21` (the row's end, never short; the copy's registers);
- `scanS` at `b2`, region 0 position `j` (`scanAddr`): against X1;
- `regS`, registers only: `b3` (the next position), `b6` (width `0`?), `b23` (`i` against the
  zeros), `b24` (the row's offset against its length), `b10`, `b11`, `b30` (the returns);
- `copyS` at `b25`: region 0 the row's word (`srcAddr`), region 1 output word `i` (`outAddr`);
- `zeroS` at `b22`: region 0 output word `i`: a zero.
-/

namespace NativeRustcVmArm.Sumcheck.RowsLeaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RowsLeaf NativeRustcVmArm.Transcript

@[expose] public section

def rowsS : SState := init [(48, false)] .sp [(.X0, .ptr 0 0)]
def regS : SState := init [] .sp

/-- Position `j`'s address, `X9 + 8 X8`. -/
def scanAddr : Sym := .bin .add .W64 (.reg .X9) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X8))
def scanS : SState := init [(8, false)] .sp (aliases := [(scanAddr, (0, 0))])

/-- Output word `i`'s address, `X2 + 8 X8`. -/
def outAddr : Sym := .bin .add .W64 (.reg .X2) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X8))
/-- The row's word, `X12 + X11`. -/
def srcAddr : Sym := .bin .add .W64 (.reg .X12) (.reg .X11)
def copyS : SState :=
  init [(8, false), (8, false)] .sp (aliases := [(srcAddr, (0, 0)), (outAddr, (1, 0))])
def zeroS : SState := init [(8, false)] .sp (aliases := [(outAddr, (0, 0))])

/-- The state after the found path's set-up (`b7`, `b12`, `b21`). -/
abbrev setS : SState := after b21 (after b12 (after b7 rowsS))

/-- `8 x` (`lsl #3`). -/
def x8 (x : Sym) : Sym := .un (.ubfm 61 60) .W64 x
/-- `k · 8 row`. -/
def kr : Sym := .bin .mul .W64 (.reg .X8) (x8 (.reg .X10))
/-- The row's end, `len - k · 8 row`. -/
def stopS : Sym := .bin .sub .W64 (.load 0 8 8) kr

/-- The registers `rs` kept. -/
def Keep (S : SState) (rs : List XReg) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

instance (S : SState) (rs : List XReg) : Decidable (Keep S rs) := by unfold Keep; infer_instance

/-- What every block keeps: SP and the callee-saved registers, X30. -/
def Ok (S S' : SState) : Prop := keeps S S' = true ∧ S'.reg .X30 = some (.reg .X30)

instance (S S' : SState) : Decidable (Ok S S') := by unfold Ok; infer_instance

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
sym_block run_b12 := exec b12 (after b7 rowsS)
sym_block run_b21 := exec b21 (after b12 (after b7 rowsS))
sym_block run_b23 := exec b23 regS
sym_block run_b24 := exec b24 regS
sym_block run_b25 := exec b25 copyS
sym_block run_b26 := exec b26 regS
sym_block run_b22 := exec b22 zeroS
sym_block run_b10 := exec b10 regS
sym_block run_b11 := exec b11 (after b10 regS)
sym_block run_b11r := exec b11 regS
sym_block run_b30 := exec b30 regS

public theorem ok_b0 : Ok rowsS (after b0 rowsS) ∧ (after b0 rowsS).mem = [] ∧
    (after b0 rowsS).reg .X8 = some (.load 0 24 8) ∧ Keep (after b0 rowsS) [.X1, .X2] := by
  decide +kernel
public theorem ok_b1 : Ok rowsS (after b1 rowsS) ∧ (after b1 rowsS).mem = [] ∧
    (after b1 rowsS).reg .X9 = some (.load 0 16 8) ∧
    (after b1 rowsS).reg .X10 = some (x8 (.reg .X8)) ∧ (after b1 rowsS).reg .X8 = some (.lit 0) ∧
    (after b1 rowsS).reg .X0 = some (.ptr 0 0) ∧ Keep (after b1 rowsS) [.X1, .X2] := by
  decide +kernel
public theorem ok_b2 : Ok scanS (after b2 scanS) ∧ (after b2 scanS).mem = [] ∧
    Keep (after b2 scanS) [.X0, .X1, .X2, .X8, .X9, .X10] := by
  decide +kernel
public theorem ok_b3 : Ok regS (after b3 regS) ∧ (after b3 regS).mem = [] ∧
    (after b3 regS).reg .X10 = some (.bin .sub .W64 (.reg .X10) (.lit 8)) ∧
    (after b3 regS).reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 1)) ∧
    Keep (after b3 regS) [.X0, .X1, .X2, .X9] := by
  decide +kernel
public theorem ok_b4 : Ok regS (after b4 regS) ∧ (after b4 regS).mem = [] := by decide +kernel
public theorem ok_b5 : Ok rowsS (after b5 rowsS) ∧ (after b5 rowsS).mem = [] ∧
    (after b5 rowsS).reg .X10 = some (.load 0 32 8) ∧ (after b5 rowsS).reg .X9 = some (.load 0 40 8) ∧
    (after b5 rowsS).reg .X1 = some (.bin .add .W64 (.load 0 32 8) (.load 0 40 8)) ∧
    (after b5 rowsS).reg .X0 = some (.ptr 0 0) ∧ Keep (after b5 rowsS) [.X2, .X8] := by
  decide +kernel
public theorem ok_b6 : Ok regS (after b6 regS) ∧ (after b6 regS).mem = [] ∧
    Keep (after b6 regS) [.X0, .X1, .X2, .X8, .X9, .X10] := by
  decide +kernel
public theorem ok_set : Ok rowsS setS ∧ setS.mem = [] ∧
    setS.reg .X13 = some (.load 0 0 8) ∧
    setS.reg .X11 = some (.bin .sub .W64 (.lit 0) (.un (.shift .LSL 3) .W64 (.reg .X9))) ∧
    setS.reg .X8 = some (.lit 0) ∧ setS.reg .X0 = some (.lit 1) ∧
    setS.reg .X12 = some (.bin .add .W64 (.load 0 0 8) (.bin .sub .W64 stopS (x8 (.reg .X10)))) ∧
    setS.reg .X10 = some (x8 (.reg .X10)) ∧ Keep setS [.X1, .X2, .X9] := by
  decide +kernel
public theorem ok_b23 : Ok regS (after b23 regS) ∧ (after b23 regS).mem = [] ∧
    Keep (after b23 regS) [.X0, .X1, .X2, .X8, .X9, .X10, .X11, .X12] := by
  decide +kernel
public theorem ok_b24 : Ok regS (after b24 regS) ∧ (after b24 regS).mem = [] ∧
    Keep (after b24 regS) [.X0, .X1, .X2, .X8, .X9, .X10, .X11, .X12] := by
  decide +kernel
public theorem ok_b25 : Ok copyS (after b25 copyS) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b25 copyS).mem = some (le8 0 0, t)) ∧
    (∀ w ∈ (after b25 copyS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (after b25 copyS).reg .X11 = some (.bin .add .W64 (.reg .X11) (.lit 8)) ∧
    (after b25 copyS).reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 1)) ∧
    Keep (after b25 copyS) [.X0, .X1, .X2, .X9, .X10, .X12] := by
  decide +kernel
public theorem ok_b22 : Ok zeroS (after b22 zeroS) ∧
    (∀ t < 8, findWrite 0 (0 + t) (after b22 zeroS).mem = some (.lit 0, t)) ∧
    (∀ w ∈ (after b22 zeroS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b22 zeroS).reg .X11 = some (.bin .add .W64 (.reg .X11) (.lit 8)) ∧
    (after b22 zeroS).reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 1)) ∧
    Keep (after b22 zeroS) [.X0, .X1, .X2, .X9, .X10, .X12] := by
  decide +kernel
public theorem ok_b26 : Ok regS (after b26 regS) ∧ (after b26 regS).mem = [] ∧
    Keep (after b26 regS) [.X0, .X1] := by decide +kernel
public theorem ok_b10 : Ok regS (after b11 (after b10 regS)) ∧ (after b11 (after b10 regS)).mem = [] ∧
    (after b11 (after b10 regS)).reg .X0 = some (.lit 0) := by decide +kernel
public theorem ok_b11 : Ok regS (after b11 regS) ∧ (after b11 regS).mem = [] ∧
    Keep (after b11 regS) [.X0, .X1] := by decide +kernel
public theorem ok_b30 : Ok regS (after b30 regS) ∧ (after b30 regS).mem = [] ∧
    (after b30 regS).reg .X0 = some (.lit 1) ∧ Keep (after b30 regS) [.X1] := by decide +kernel

public theorem exit_b0 : exec b0 rowsS = some (after b0 rowsS,
    .cond (.cmp .eq .W64 (.load 0 24 8) (.lit 0)) NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b0.trans (by rw [after_eq run_b0])

public theorem exit_b1 : exec b1 rowsS = some (after b1 rowsS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem exit_b2 : exec b2 scanS = some (after b2 scanS,
    .cond (.cmp .eq .W64 (.load 0 0 8) (.reg .X1)) NativeRustcVmArm.Vm.RowsLeaf.label_4) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem exit_b3 : exec b3 regS = some (after b3 regS,
    .cond (SBool.cmp .eq .W64 (.reg .X10) (.lit 8)).not NativeRustcVmArm.Vm.RowsLeaf.label_2) :=
  run_b3.trans (by rw [after_eq run_b3])

public theorem exit_b4 : exec b4 regS = some (after b4 regS, .jump NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b4.trans (by rw [after_eq run_b4])

/-- The width used by `b5`. -/
public abbrev widthS : Sym := .bin .add .W64 (.load 0 32 8) (.load 0 40 8)

public theorem exit_b5 : exec b5 rowsS = some (after b5 rowsS,
    .cond ((SBool.cmp .ult .W64 widthS (.lit 64)).not.and
      (SBool.cmp .eq .W64 widthS (.lit 64)).not) NativeRustcVmArm.Vm.RowsLeaf.label_9) :=
  run_b5.trans (by rw [after_eq run_b5])

public theorem exit_b6 : exec b6 regS = some (after b6 regS,
    .cond (.cmp .eq .W64 (.reg .X1) (.lit 0)) NativeRustcVmArm.Vm.RowsLeaf.label_27) :=
  run_b6.trans (by rw [after_eq run_b6])

/-- The overflow flag used by `b7`, zero when the row fits. -/
@[expose] public def overflowS : Sym :=
  .ite (SBool.cmp .ult .W64 (.load 0 8 8) kr).not
    (.un .trunc .W32 (.ite (.cmp .eq .W64 (.lit 0) (.bin .umulh .W64 (.reg .X8) (x8 (.reg .X10))))
      (.lit 0) (.lit 1))) (.lit 1)

public theorem exit_b7 : exec b7 rowsS = some (after b7 rowsS,
    .cond (.cmp .eq .W32 overflowS (.lit 0)) NativeRustcVmArm.Vm.RowsLeaf.label_11) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)

public theorem exit_b12 : exec b12 (after b7 rowsS) = some (after b12 (after b7 rowsS),
    .cond (SBool.cmp .ult .W64 stopS (x8 (.reg .X10))).not NativeRustcVmArm.Vm.RowsLeaf.label_19) :=
  run_b12.trans (by rw [after_eq run_b12]; rfl)

public theorem exit_b21 : exec b21 (after b12 (after b7 rowsS)) =
    some (setS, .jump NativeRustcVmArm.Vm.RowsLeaf.label_21) :=
  run_b21.trans (by rw [show setS = _ from after_eq run_b21])

public theorem exit_b30 : exec b30 regS = some (after b30 regS, .ret) :=
  run_b30.trans (by rw [after_eq run_b30])

end NativeRustcVmArm.Sumcheck.RowsLeaf
