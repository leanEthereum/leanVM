module

public import NativeRustcVmArm.Tables.PublicInputPhase.Exec
public import NativeRustcVmArm.Tables.Frame

/-! Symbolic certificates for the public-input frame and its call arguments. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model

@[expose] public section

abbrev slots : List (Nat × XReg) :=
  [(848, .X29), (864, .X30), (872, .X21), (880, .X20), (888, .X19)]

abbrev keep : List XReg := [.X22, .X23, .X24, .X25, .X26, .X27, .X28]

abbrev zeroLabel : Label := ".Lanon.a75d6d9e6a8990b4224ef13f18552af8.0"

def FrameW (S : SState) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 896 ∧ ∀ p ∈ slots, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off

instance (S : SState) : Decidable (FrameW S) := by unfold FrameW; infer_instance

def WordW (S : SState) (o : Nat) (v : Sym) : Prop := ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)

instance (S : SState) (o : Nat) (v : Sym) : Decidable (WordW S o v) := by
  unfold WordW; infer_instance

def NoW (S : SState) (o : Nat) : Prop := ∀ i < 8, findWrite 0 (o + i) S.mem = none

instance (S : SState) (o : Nat) : Decidable (NoW S o) := by unfold NoW; infer_instance

abbrev Regs (S : SState) (rs : List (XReg × Sym)) : Prop := ∀ p ∈ rs, S.reg p.1 = some p.2

abbrev InterpOk (S : SState) (i : Nat) : Prop :=
  S.sp = .ptr 0 0 ∧ FrameW S ∧ (∀ r ∈ keep, S.reg r = some (.reg r)) ∧
  Regs S [(.X0, .ptr 0 776), (.X1, .lit 2), (.X2, .ptr 0 800), (.X3, .lit 2),
    (.X4, .ptr 0 8), (.X5, .lit 1), (.X19, .reg .X19), (.X20, .reg .X20), (.X21, .ptr 1 0)] ∧
  WordW S 800 (.load 1 (8 * i) 8) ∧ WordW S 808 (.lit 0) ∧ WordW S 816 (.lit 0) ∧
  WordW S 824 (.load 1 (8 * i + 16) 8) ∧ WordW S 832 (.lit 0) ∧ WordW S 840 (.lit 0) ∧
  NoW S 8 ∧ NoW S 16 ∧ NoW S 24

abbrev PushOk (S : SState) (col : Nat) (value : Sym) : Prop :=
  Regs S [(.X0, .reg .X19), (.X1, .lit col), (.X2, .ptr 0 32), (.X3, .reg .X20), (.X4, value),
    (.X19, .reg .X19), (.X20, .reg .X20), (.X21, .reg .X21)]

end

public section

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 896 := by native_decide

theorem ok_b0 : (Bus.after b0 entryS).sp = .ptr 0 0 ∧ slotsOk (Bus.after b0 entryS) slots = true ∧
    (∀ w ∈ (Bus.after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 896) ∧
    (∀ r ∈ keep, (Bus.after b0 entryS).reg r = some (.reg r)) ∧
    Regs (Bus.after b0 entryS) [(.X0, .ptr 0 8), (.X1, .reg .X0),
      (.X19, .reg .X3), (.X20, .reg .X1), (.X21, .reg .X2)] := by
  rw [Bus.after_eq run_b0]; native_decide

theorem ok_b3 : (Bus.after b3 sF).reg .X20 = some (.ite
    ((SBool.cmp .ult .W64 (.reg .X0) (.lit 1)).not.and (SBool.cmp .eq .W64 (.reg .X0) (.lit 1)).not)
    (.reg .X0) (.lit 1)) := by
  rw [Bus.after_eq run_b3]; native_decide

theorem ok_b4 : InterpOk (Bus.after b4 pubS) 0 ∧
    WordW (Bus.after b4 pubS) 32 (.load 0 8 8) ∧ WordW (Bus.after b4 pubS) 40 (.load 0 16 8) ∧
    WordW (Bus.after b4 pubS) 48 (.load 0 24 8) ∧
    (∀ j < 90, NoW (Bus.after b4 pubS) (56 + 8 * j)) := by
  rw [Bus.after_eq run_b4]; native_decide

theorem ok_b7 : InterpOk (Bus.after b7 pubS) 1 ∧
    (∀ j < 93, NoW (Bus.after b7 pubS) (32 + 8 * j)) := by
  rw [Bus.after_eq run_b7]; native_decide

theorem ok_b5 : PushOk (Bus.after b5 sF) 0 (.ptr 0 776) := by
  rw [Bus.after_eq run_b5]; native_decide

theorem ok_b8 : PushOk (Bus.after b8 sF) 1 (.ptr 0 776) := by
  rw [Bus.after_eq run_b8]; native_decide

theorem ok_b10 : PushOk (Bus.after b10 sF) 2 (.label zeroLabel) := by
  rw [Bus.after_eq run_b10]; native_decide

theorem ok_b11 : exitOk (Bus.after b11 sF) 896 slots keep = true ∧ (Bus.after b11 sF).mem = [] ∧
    (Bus.after b11 sF).reg .X0 = some (.reg .X0) := by
  rw [Bus.after_eq run_b11]; native_decide

end

end NativeRustcVmArm.Tables.PublicInputPhase
