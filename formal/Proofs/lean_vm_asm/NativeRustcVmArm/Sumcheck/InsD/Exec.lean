module

public import NativeRustcVmArm.Transcript.Glue
public import Bridge.NativeRustcVmArm.Code.Vm.TranscriptInsD
public import Bridge.NativeRustcVmArm.Code.Vm.TranscriptInsD.Names
public meta import Bridge.NativeRustcVmArm.Code.Vm.TranscriptInsD
public meta import NativeRustcVmArm.Transcript.Glue

/-!
# `ins_d`'s blocks, run by the symbolic executor (AArch64)

A leaf with no frame. rustc indexes the `QUERY_CAP` words modulo `223` by a reciprocal
multiplication by X8 = `magic` and a correction (`q223 x`, the quotient `x / 223`); region 0, where a block reads or
writes the words, is the words it touches, at the address its index computation gives (the
aliases):

- `regS`, registers only: `b0` (X8 = `magic`, X9 = `0`; `n = 0`?), `b1` (X10 = `-1784`), `b3`
  (the next index), `b4` (X9 = `n`), `b6` (`ret` with X0 = `n`), `b7` (X10 = `min n 222`), `b8`
  (the shift's registers);
- `scanS` at `b2` (word X9 against `x`), and `b5` after it (equal?);
- `shiftS` at `b9` (word `j` from word `j - 1`, `j` = X16, the store at X12, the load at
  X13 + 8 X11);
- `endS` at `b10` (word X9 set to `x`, `ret` with X0 = `n + 1`).
-/

namespace NativeRustcVmArm.Sumcheck.InsD

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TranscriptInsD
open NativeRustcVmArm.Transcript

@[expose] public section

/-- The multiplier rustc divides by `223` with. -/
def magic : Nat := 2729787239607243065

/-- `x / 223`, as rustc computes it with X8 = `magic`: the high half `h` of `x` times `magic`, then
`(h + (x - h) / 2) >> 7`. -/
def q223 (x : Sym) : Sym :=
  .un (.ubfm 7 63) .W64 (.bin .add .W64 (.bin .umulh .W64 x (.reg .X8))
    (.un (.shift .LSR 1) .W64 (.bin .sub .W64 x (.bin .umulh .W64 x (.reg .X8)))))

/-- `x << 3` in an address (`[xn, xm, lsl #3]`). -/
def ext3 (x : Sym) : Sym := .un (.memExtend ⟨.UXTX, .E3⟩) .W64 x

/-- Word X9's address, as `b2` computes it. -/
def scanAddr : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (q223 (.reg .X9)) (.reg .X10)) (.reg .X0))
    (ext3 (.reg .X9))

/-- Word `j - 1`'s address, as `b9` computes it. -/
def loadAddr : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (q223 (.reg .X14)) (.reg .X15)) (.reg .X13))
    (ext3 (.reg .X11))

/-- Word `j`'s address, as `b9` computes it. -/
def storeAddr : Sym :=
  .bin .add .W64 (.reg .X12)
    (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.bin .mul .W64 (q223 (.reg .X16)) (.reg .X15)))

/-- Word X9's address, as `b10` computes it. -/
def endAddr : Sym :=
  .bin .add .W64 (.reg .X0)
    (ext3 (.bin .sub .W64 (.reg .X9) (.bin .mul .W64 (q223 (.reg .X9)) (.lit 223))))

def regS : SState := init [] .sp
def scanS : SState := init [(8, false)] .sp (aliases := [(scanAddr, (0, 0))])
def shiftS : SState :=
  init [(16, false)] .sp (aliases := [(loadAddr, (0, 0)), (storeAddr, (0, 8))])
def endS : SState := init [(8, false)] .sp (aliases := [(endAddr, (0, 0))])

/-- `min n 222`. -/
def min222 : Sym :=
  .ite (SBool.cmp .ult .W64 (.reg .X1) (.lit 222)) (.reg .X1) (.lit 222)

/-- `X10 + (X11 - 1)`, the loop's next `j - 1`. -/
def jNext : Sym := .bin .add .W64 (.reg .X10) (.bin .sub .W64 (.reg .X11) (.lit 1))

/-- `b2`'s state, `b5`'s start. -/
def S2 : SState := after b2 scanS

/-- What a block keeps: no store, SP and the callee-saved registers, the registers outside
`rs`. -/
def RegsOk (S S' : SState) (rs : List XReg) : Prop :=
  S'.mem = [] ∧ keeps S S' = true ∧ ∀ r ∈ allXRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List XReg) : Decidable (RegsOk S S' rs) := by
  unfold RegsOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 regS
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 scanS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 S2
sym_block run_b6 := exec b6 regS
sym_block run_b7 := exec b7 regS
sym_block run_b8 := exec b8 regS
sym_block run_b9 := exec b9 shiftS
sym_block run_b10 := exec b10 endS

public theorem exit_b0 : exec b0 regS = some (after b0 regS, .cond
    (SBool.cmp .eq .W64 (.reg .X1) (.lit 0)) NativeRustcVmArm.Vm.TranscriptInsD.label_7) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : RegsOk regS (after b0 regS) [.X8, .X9] ∧
    (after b0 regS).reg .X8 = some (.lit magic) ∧ (after b0 regS).reg .X9 = some (.lit 0) := by
  decide +kernel
public theorem exit_b1 : exec b1 regS = some (after b1 regS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : RegsOk regS (after b1 regS) [.X10] ∧
    (after b1 regS).reg .X10 = some (.lit 18446744073709549832) := by
  decide +kernel
public theorem exit_b2 : exec b2 scanS = some (S2, .cond
    (SBool.cmp .ult .W64 (.load 0 0 8) (.reg .X2)).not NativeRustcVmArm.Vm.TranscriptInsD.label_5) :=
  run_b2.trans (by rw [show S2 = _ from after_eq run_b2])
public theorem ok_b2 : RegsOk scanS S2 [.X11, .X12] := by decide +kernel
public theorem exit_b3 : exec b3 regS = some (after b3 regS, .cond
    (SBool.cmp .eq .W64 (.reg .X1) (.bin .add .W64 (.reg .X9) (.lit 1))).not
    NativeRustcVmArm.Vm.TranscriptInsD.label_2) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : RegsOk regS (after b3 regS) [.X9] ∧
    (after b3 regS).reg .X9 = some (.bin .add .W64 (.reg .X9) (.lit 1)) := by
  decide +kernel
public theorem exit_b4 : exec b4 regS = some (after b4 regS,
    .jump NativeRustcVmArm.Vm.TranscriptInsD.label_10) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : RegsOk regS (after b4 regS) [.X9] ∧
    (after b4 regS).reg .X9 = some (.reg .X1) := by
  decide +kernel
public theorem exit_b5 : exec b5 S2 = some (after b5 S2, .cond
    (SBool.cmp .eq .W64 (.load 0 0 8) (.reg .X2)).not NativeRustcVmArm.Vm.TranscriptInsD.label_7) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : RegsOk scanS (after b5 S2) [.X11, .X12] := by decide +kernel
public theorem exit_b6 : exec b6 regS = some (after b6 regS, .ret) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : RegsOk regS (after b6 regS) [.X0] ∧
    (after b6 regS).reg .X0 = some (.reg .X1) := by
  decide +kernel
public theorem exit_b7 : exec b7 regS = some (after b7 regS, .cond
    ((SBool.cmp .ult .W64 min222 (.reg .X9)).or (SBool.cmp .eq .W64 min222 (.reg .X9)))
    NativeRustcVmArm.Vm.TranscriptInsD.label_10) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)
public theorem ok_b7 : RegsOk regS (after b7 regS) [.X10] ∧
    (after b7 regS).reg .X10 = some min222 := by
  decide +kernel
public theorem exit_b8 : exec b8 regS = some (after b8 regS, .fall) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : RegsOk regS (after b8 regS) [.X11, .X12, .X13, .X14, .X15, .X16] ∧
    (after b8 regS).reg .X11 = some (.lit 0) ∧
    (after b8 regS).reg .X12 =
      some (.bin .add .W64 (.reg .X0) (.un (.shift .LSL 3) .W64 (.reg .X10))) ∧
    (after b8 regS).reg .X13 = some (.bin .sub .W64
      (.bin .add .W64 (.reg .X0) (.un (.shift .LSL 3) .W64 (.reg .X10))) (.lit 8)) ∧
    (after b8 regS).reg .X14 = some (.bin .sub .W64 (.reg .X10) (.lit 1)) ∧
    (after b8 regS).reg .X15 = some (.lit 18446744073709549832) ∧
    (after b8 regS).reg .X16 = some (.reg .X10) := by
  decide +kernel
public theorem exit_b9 : exec b9 shiftS = some (after b9 shiftS, .cond
    ((SBool.cmp .ult .W64 jNext (.reg .X9)).not.and (SBool.cmp .eq .W64 jNext (.reg .X9)).not)
    NativeRustcVmArm.Vm.TranscriptInsD.label_9) :=
  run_b9.trans (by rw [after_eq run_b9]; rfl)
public theorem ok_b9 :
    (∀ t < 8, findWrite 0 (8 + t) (after b9 shiftS).mem = some (.load 0 0 8, t)) ∧
    (∀ w ∈ (after b9 shiftS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    keeps shiftS (after b9 shiftS) = true ∧
    (after b9 shiftS).reg .X11 = some (.bin .sub .W64 (.reg .X11) (.lit 1)) ∧
    (after b9 shiftS).reg .X12 = some (.bin .sub .W64 (.reg .X12) (.lit 8)) ∧
    (after b9 shiftS).reg .X14 = some (.bin .sub .W64 (.reg .X14) (.lit 1)) ∧
    (after b9 shiftS).reg .X16 = some (.bin .sub .W64 (.reg .X16) (.lit 1)) ∧
    ∀ r ∈ allXRegs, [XReg.X3, .X11, .X12, .X14, .X16, .X17, .X18].contains r = false →
      (after b9 shiftS).reg r = shiftS.reg r := by
  decide +kernel
public theorem exit_b10 : exec b10 endS = some (after b10 endS, .ret) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 :
    (∀ t < 8, findWrite 0 t (after b10 endS).mem = some (.reg .X2, t)) ∧
    (∀ w ∈ (after b10 endS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 8) ∧
    keeps endS (after b10 endS) = true ∧
    (after b10 endS).reg .X0 = some (.bin .add .W64 (.reg .X1) (.lit 1)) ∧
    (after b10 endS).reg .X30 = some (.reg .X30) := by
  decide +kernel

end NativeRustcVmArm.Sumcheck.InsD
