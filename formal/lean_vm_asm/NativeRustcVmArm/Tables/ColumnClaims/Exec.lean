module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Code.Vm.TableColumnClaims
public meta import NativeRustcVmArm.Code.Vm.TableColumnClaims

/-!
# `table_column_claims`'s blocks, run by the symbolic executor

Region 0 is the 80-byte frame. The setup blocks read the evaluations in region 1. A scan reads one evaluation in `valueS` and then the column's virtual flag in `flagS`; the other loop blocks only use registers.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableColumnClaims

@[expose] public section

/-- The frame below SP and the evaluations at X0. -/
def entryS : SState := init [(80, true), (15264, false)] (.ptr 0 80) [(.X0, .ptr 1 0)]
/-- In the frame, the evaluations at X20. -/
def setS : SState := init [(80, true), (15264, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
/-- In the frame. -/
def sF : SState := init [(80, true)] (.ptr 0 0)
/-- In the frame, the current 16-byte evaluation at `r`. -/
def valueS (r : XReg) : SState := init [(80, true), (16, false)] (.ptr 0 0) [(r, .ptr 1 0)]
/-- The address operand of `ldrb w8, [x24, r]`. -/
def flagAddr (r : XReg) : Sym :=
  mkBin .add .W64 (.reg .X24) (mkUn (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg r))
/-- In the frame, with the single flag byte for the current column. -/
def flagS (r : XReg) : SState :=
  init [(80, true), (1, false)] (.ptr 0 0) [] [] [] [(flagAddr r, 1, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 setS
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 sF
sym_block run_b5 := exec b5 (valueS .X25)
sym_block run_b6 := exec b6 (flagS .X23)
sym_block run_b7 := exec b7 sF
sym_block run_b8 := exec b8 setS
sym_block run_b9 := exec b9 setS
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 sF
sym_block run_b13 := exec b13 (valueS .X25)
sym_block run_b14 := exec b14 (flagS .X23)
sym_block run_b15 := exec b15 sF
sym_block run_b16 := exec b16 setS
sym_block run_b17 := exec b17 setS
sym_block run_b18 := exec b18 sF
sym_block run_b19 := exec b19 sF
sym_block run_b20 := exec b20 sF
sym_block run_b21 := exec b21 (valueS .X25)
sym_block run_b22 := exec b22 (flagS .X23)
sym_block run_b23 := exec b23 sF
sym_block run_b24 := exec b24 setS
sym_block run_b25 := exec b25 setS
sym_block run_b26 := exec b26 sF
sym_block run_b27 := exec b27 sF
sym_block run_b28 := exec b28 sF
sym_block run_b29 := exec b29 (valueS .X25)
sym_block run_b30 := exec b30 (flagS .X23)
sym_block run_b31 := exec b31 sF
sym_block run_b32 := exec b32 setS
sym_block run_b33 := exec b33 setS
sym_block run_b34 := exec b34 sF
sym_block run_b35 := exec b35 sF
sym_block run_b36 := exec b36 sF
sym_block run_b37 := exec b37 (valueS .X25)
sym_block run_b38 := exec b38 (flagS .X23)
sym_block run_b39 := exec b39 sF
sym_block run_b40 := exec b40 setS
sym_block run_b41 := exec b41 setS
sym_block run_b42 := exec b42 sF
sym_block run_b43 := exec b43 sF
sym_block run_b44 := exec b44 sF
sym_block run_b45 := exec b45 (valueS .X23)
sym_block run_b46 := exec b46 (flagS .X22)
sym_block run_b47 := exec b47 sF
sym_block run_b48 := exec b48 sF
sym_block run_b49 := exec b49 sF

end NativeRustcVmArm.Tables.ColumnClaims
