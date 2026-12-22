module

public import Bridge.NativeRustcVmArm.Code.Vm.TableColumnClaims.Names
public import NativeRustcVmArm.Tables.ColumnClaims.Loop

/-!
# Placement of the six column scans

Each scan has the same six stages. The last uses a different set of registers because X20 is then available for the point pointer.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableColumnClaims

set_option Elab.async false

@[expose] public section

variable [Host] {k : Nat}

/-- Table 0's scan. -/
def lb0 (hp : Placed code k) : LB k R04 0 b5Offset b8Offset where
  jf := b3Offset
  jp := b2Offset
  ja := b4Offset
  jv := b6Offset
  jl := b7Offset
  ls := label_4
  lp := label_2
  la := label_3
  le := label_6
  scan := Window.ofRun hp b5_in_code (by decide) run_b5 (by decide)
  flag := Window.ofRun hp b6_in_code (by decide) run_b6 (by decide)
  skip := Window.ofRun hp b7_in_code (by decide) run_b7 (by decide)
  push := Window.ofRun hp b2_in_code (by decide) run_b2 (by decide)
  result := Window.ofRun hp b3_in_code (by decide) run_b3 (by decide)
  advance := Window.ofRun hp b4_in_code (by decide) run_b4 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b5]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b6]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b7]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b2]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b3]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b4]; decide
  callee := by decide
  labelScan := hp.label (j := b5Offset) label_4_at
  labelPush := hp.label (j := b2Offset) label_2_at
  labelAdvance := hp.label (j := b4Offset) label_3_at
  labelEnd := hp.label (j := b8Offset) label_6_at

/-- Table 1's scan. -/
def lb1 (hp : Placed code k) : LB k R04 1 b13Offset b16Offset where
  jf := b11Offset
  jp := b10Offset
  ja := b12Offset
  jv := b14Offset
  jl := b15Offset
  ls := label_10
  lp := label_8
  la := label_9
  le := label_12
  scan := Window.ofRun hp b13_in_code (by decide) run_b13 (by decide)
  flag := Window.ofRun hp b14_in_code (by decide) run_b14 (by decide)
  skip := Window.ofRun hp b15_in_code (by decide) run_b15 (by decide)
  push := Window.ofRun hp b10_in_code (by decide) run_b10 (by decide)
  result := Window.ofRun hp b11_in_code (by decide) run_b11 (by decide)
  advance := Window.ofRun hp b12_in_code (by decide) run_b12 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b13]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b14]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b15]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b10]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b11]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b12]; decide
  callee := by decide
  labelScan := hp.label (j := b13Offset) label_10_at
  labelPush := hp.label (j := b10Offset) label_8_at
  labelAdvance := hp.label (j := b12Offset) label_9_at
  labelEnd := hp.label (j := b16Offset) label_12_at

/-- Table 2's scan. -/
def lb2 (hp : Placed code k) : LB k R04 2 b21Offset b24Offset where
  jf := b19Offset
  jp := b18Offset
  ja := b20Offset
  jv := b22Offset
  jl := b23Offset
  ls := label_16
  lp := label_14
  la := label_15
  le := label_18
  scan := Window.ofRun hp b21_in_code (by decide) run_b21 (by decide)
  flag := Window.ofRun hp b22_in_code (by decide) run_b22 (by decide)
  skip := Window.ofRun hp b23_in_code (by decide) run_b23 (by decide)
  push := Window.ofRun hp b18_in_code (by decide) run_b18 (by decide)
  result := Window.ofRun hp b19_in_code (by decide) run_b19 (by decide)
  advance := Window.ofRun hp b20_in_code (by decide) run_b20 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b21]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b22]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b23]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b18]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b19]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b20]; decide
  callee := by decide
  labelScan := hp.label (j := b21Offset) label_16_at
  labelPush := hp.label (j := b18Offset) label_14_at
  labelAdvance := hp.label (j := b20Offset) label_15_at
  labelEnd := hp.label (j := b24Offset) label_18_at

/-- Table 3's scan. -/
def lb3 (hp : Placed code k) : LB k R04 3 b29Offset b32Offset where
  jf := b27Offset
  jp := b26Offset
  ja := b28Offset
  jv := b30Offset
  jl := b31Offset
  ls := label_22
  lp := label_20
  la := label_21
  le := label_24
  scan := Window.ofRun hp b29_in_code (by decide) run_b29 (by decide)
  flag := Window.ofRun hp b30_in_code (by decide) run_b30 (by decide)
  skip := Window.ofRun hp b31_in_code (by decide) run_b31 (by decide)
  push := Window.ofRun hp b26_in_code (by decide) run_b26 (by decide)
  result := Window.ofRun hp b27_in_code (by decide) run_b27 (by decide)
  advance := Window.ofRun hp b28_in_code (by decide) run_b28 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b29]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b30]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b31]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b26]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b27]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b28]; decide
  callee := by decide
  labelScan := hp.label (j := b29Offset) label_22_at
  labelPush := hp.label (j := b26Offset) label_20_at
  labelAdvance := hp.label (j := b28Offset) label_21_at
  labelEnd := hp.label (j := b32Offset) label_24_at

/-- Table 4's scan. -/
def lb4 (hp : Placed code k) : LB k R04 4 b37Offset b40Offset where
  jf := b35Offset
  jp := b34Offset
  ja := b36Offset
  jv := b38Offset
  jl := b39Offset
  ls := label_28
  lp := label_26
  la := label_27
  le := label_30
  scan := Window.ofRun hp b37_in_code (by decide) run_b37 (by decide)
  flag := Window.ofRun hp b38_in_code (by decide) run_b38 (by decide)
  skip := Window.ofRun hp b39_in_code (by decide) run_b39 (by decide)
  push := Window.ofRun hp b34_in_code (by decide) run_b34 (by decide)
  result := Window.ofRun hp b35_in_code (by decide) run_b35 (by decide)
  advance := Window.ofRun hp b36_in_code (by decide) run_b36 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b37]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R04, Bus.after_eq run_b38]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b39]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b34]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b35]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b36]; decide
  callee := by decide
  labelScan := hp.label (j := b37Offset) label_28_at
  labelPush := hp.label (j := b34Offset) label_26_at
  labelAdvance := hp.label (j := b36Offset) label_27_at
  labelEnd := hp.label (j := b40Offset) label_30_at

/-- Table 5's scan. -/
def lb5 (hp : Placed code k) : LB k R5 5 b45Offset b48Offset where
  jf := b43Offset
  jp := b42Offset
  ja := b44Offset
  jv := b46Offset
  jl := b47Offset
  ls := label_34
  lp := label_32
  la := label_33
  le := label_36
  scan := Window.ofRun hp b45_in_code (by decide) run_b45 (by decide)
  flag := Window.ofRun hp b46_in_code (by decide) run_b46 (by decide)
  skip := Window.ofRun hp b47_in_code (by decide) run_b47 (by decide)
  push := Window.ofRun hp b42_in_code (by decide) run_b42 (by decide)
  result := Window.ofRun hp b43_in_code (by decide) run_b43 (by decide)
  advance := Window.ofRun hp b44_in_code (by decide) run_b44 (by decide)
  scanOk := by simp only [Window.result, Window.ofRun, R5, Bus.after_eq run_b45]; decide
  flagOk := by simp only [Window.result, Window.ofRun, R5, Bus.after_eq run_b46]; decide
  skipOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b47]; decide
  pushOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b42]; decide
  resultOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b43]; decide
  advanceOk := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b44]; decide
  callee := by decide
  labelScan := hp.label (j := b45Offset) label_34_at
  labelPush := hp.label (j := b42Offset) label_32_at
  labelAdvance := hp.label (j := b44Offset) label_33_at
  labelEnd := hp.label (j := b48Offset) label_36_at

end

end NativeRustcVmArm.Tables.ColumnClaims
