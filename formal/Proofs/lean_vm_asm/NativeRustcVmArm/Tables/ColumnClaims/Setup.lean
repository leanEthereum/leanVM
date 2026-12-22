module

public import NativeRustcVmArm.Tables.ColumnClaims.Loop

/-!
# The table setup blocks

The count block chooses the value slice and skips an empty table. The point block chooses the point slice and initializes the global column counter.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TableColumnClaims
open NativeVm.Model NativeRustcVm.Tables

set_option Elab.async false

@[expose] public section

abbrev valueCount (i : Nat) : Sym := .load 1 (4024 * i + 728) 8
abbrev validCount (i : Nat) : SBool := .cmp .ult .W64 (valueCount i) (.lit 138)
abbrev countAddr (i : Nat) : Sym :=
  .ite (validCount i) (.ptr 1 ((4024 * i + 736 : Nat) : Int)) (.lit 8)
abbrev triple (v : Sym) : Sym := .bin .add .W64 v (.un (.shift .LSL 1) .W64 v)
abbrev countBytes (i : Nat) : Sym :=
  .ite (validCount i) (.un (.ubfm 61 60) .W64 (triple (valueCount i))) (.lit 0)
abbrev emptyTable (i : Nat) : SBool := .cmp .eq .W64 (countBytes i) (.lit 0)

abbrev pointCount (i : Nat) : Sym := .load 1 (4024 * i) 8
abbrev validPoint (i : Nat) : SBool := .cmp .ult .W64 (pointCount i) (.lit 31)
abbrev pointAddr (i : Nat) : Sym :=
  .ite (validPoint i) (.ptr 1 ((4024 * i + 8 : Nat) : Int)) (.lit 8)
abbrev pointLength (i : Nat) : Sym := .ite (validPoint i) (pointCount i) (.lit 0)

abbrev CountShape (R : Regs) (i : Nat) (S : SState) : Prop :=
  S.reg R.a = some (countAddr i) ∧ S.reg R.n = some (countBytes i)

abbrev PointShape (R : Regs) (i : Nat) (S : SState) : Prop :=
  S.reg R.p = some (pointAddr i) ∧ S.reg R.l = some (pointLength i) ∧
  S.reg R.c = some (.lit (globalColumnBasesW.getD i 0))

/-- The nonentry count block. -/
structure CountBlock [Host] (k : Nat) (R : Regs) (i j ja je : Nat) where
  le : Label
  block : Window k j ja setS (.cond (emptyTable i) le)
  ok : Quiet block.result ∧ Preserves setS block.result (carryRegs ++ keep) ∧ CountShape R i block.result
  target : Labels.label le = Host.addrOf (k + je)

/-- The nonempty table's point block. -/
structure PointBlock [Host] (k : Nat) (R : Regs) (i ja js : Nat) where
  z : Nat
  ls : Label
  block : Window k ja z setS (.jump ls)
  ok : Quiet block.result ∧
    Preserves setS block.result ([XReg.X19, .X25, R.a, R.n] ++ keep) ∧ PointShape R i block.result
  x20 : i < 5 → block.result.reg .X20 = some (.ptr 1 0)
  target : Labels.label ls = Host.addrOf (k + js)

variable [Host] {k : Nat}

/-- The prologue and the first table's count check. -/
def entryBlock (hp : Placed code k) : Window k b0Offset b1Offset entryS (.cond (emptyTable 0) label_6) :=
  Window.ofRun hp b0_in_code (by native_decide) run_b0 (by native_decide)

omit [Host] in
theorem entryOk : (Bus.after b0 entryS).sp = .ptr 0 0 ∧ slotsOk (Bus.after b0 entryS) slots = true ∧
    (∀ w ∈ (Bus.after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (∀ r ∈ keep, (Bus.after b0 entryS).reg r = some (.reg r)) ∧
    (Bus.after b0 entryS).reg .X19 = some (.reg .X1) ∧
    (Bus.after b0 entryS).reg .X20 = some (.ptr 1 0) ∧
    (Bus.after b0 entryS).reg .X25 = some (.label (itemLabel .keccakVirtual)) ∧
    CountShape R04 0 (Bus.after b0 entryS) := by
  rw [Bus.after_eq run_b0]; native_decide

def point0 (hp : Placed code k) : PointBlock k R04 0 b1Offset b5Offset where
  z := b2Offset
  ls := label_4
  block := Window.ofRun hp b1_in_code (by native_decide) run_b1 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b1]; native_decide
  x20 _ := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b1]; native_decide
  target := hp.label (j := b5Offset) label_4_at

def count1 (hp : Placed code k) : CountBlock k R04 1 b8Offset b9Offset b16Offset where
  le := label_12
  block := Window.ofRun hp b8_in_code (by native_decide) run_b8 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b8]; native_decide
  target := hp.label (j := b16Offset) label_12_at

def point1 (hp : Placed code k) : PointBlock k R04 1 b9Offset b13Offset where
  z := b10Offset
  ls := label_10
  block := Window.ofRun hp b9_in_code (by native_decide) run_b9 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b9]; native_decide
  x20 _ := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b9]; native_decide
  target := hp.label (j := b13Offset) label_10_at

def count2 (hp : Placed code k) : CountBlock k R04 2 b16Offset b17Offset b24Offset where
  le := label_18
  block := Window.ofRun hp b16_in_code (by native_decide) run_b16 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b16]; native_decide
  target := hp.label (j := b24Offset) label_18_at

def point2 (hp : Placed code k) : PointBlock k R04 2 b17Offset b21Offset where
  z := b18Offset
  ls := label_16
  block := Window.ofRun hp b17_in_code (by native_decide) run_b17 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b17]; native_decide
  x20 _ := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b17]; native_decide
  target := hp.label (j := b21Offset) label_16_at

def count3 (hp : Placed code k) : CountBlock k R04 3 b24Offset b25Offset b32Offset where
  le := label_24
  block := Window.ofRun hp b24_in_code (by native_decide) run_b24 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b24]; native_decide
  target := hp.label (j := b32Offset) label_24_at

def point3 (hp : Placed code k) : PointBlock k R04 3 b25Offset b29Offset where
  z := b26Offset
  ls := label_22
  block := Window.ofRun hp b25_in_code (by native_decide) run_b25 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b25]; native_decide
  x20 _ := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b25]; native_decide
  target := hp.label (j := b29Offset) label_22_at

def count4 (hp : Placed code k) : CountBlock k R04 4 b32Offset b33Offset b40Offset where
  le := label_30
  block := Window.ofRun hp b32_in_code (by native_decide) run_b32 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b32]; native_decide
  target := hp.label (j := b40Offset) label_30_at

def point4 (hp : Placed code k) : PointBlock k R04 4 b33Offset b37Offset where
  z := b34Offset
  ls := label_28
  block := Window.ofRun hp b33_in_code (by native_decide) run_b33 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b33]; native_decide
  x20 _ := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b33]; native_decide
  target := hp.label (j := b37Offset) label_28_at

def count5 (hp : Placed code k) : CountBlock k R5 5 b40Offset b41Offset b48Offset where
  le := label_36
  block := Window.ofRun hp b40_in_code (by native_decide) run_b40 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b40]; native_decide
  target := hp.label (j := b48Offset) label_36_at

def point5 (hp : Placed code k) : PointBlock k R5 5 b41Offset b45Offset where
  z := b42Offset
  ls := label_34
  block := Window.ofRun hp b41_in_code (by native_decide) run_b41 (by native_decide)
  ok := by simp only [Window.result, Window.ofRun, Bus.after_eq run_b41]; native_decide
  x20 h := absurd h (by native_decide)
  target := hp.label (j := b45Offset) label_34_at

end

end NativeRustcVmArm.Tables.ColumnClaims
