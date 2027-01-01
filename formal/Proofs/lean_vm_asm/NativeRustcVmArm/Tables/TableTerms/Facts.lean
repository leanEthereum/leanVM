module

public import Bridge.NativeRustcVmArm.Code.Vm.TableTerms.Names
public import NativeRustcVmArm.Tables.TableTerms.Lemmas

/-!
# `table_terms`: what its blocks do

Each block's result as the proofs read it (`ok_b<k>`, checked on the executor's literal results),
the blocks' places, the labels.
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableTerms
open NativeRustcVmArm.Ring
open NativeRustcVmArm.Bus (after)
open NativeRustcVm.Layout (formBufBytes formCap)
open NativeRustcVm.Tables (tableEvalBytes)

@[expose] public section

/-- All callee-saved registers but X30. -/
abbrev cs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

/-- The registers the body of a table keeps from `b4` to `b8`: the loop's and the running sum's. -/
abbrev lr : List XReg := [.X19, .X20, .X21, .X22, .X24, .X26, .X27, .X28, .X29]

/-- Registers a block keeps. -/
def keeps (S : SState) (L : List XReg) : Bool := L.all fun r ↦ S.reg r == some (.reg r)

/-- The arguments `b4`, `b5`, `b6` pass to `evaluate`: the scratch result at `152`, form `j`'s
terms (region 1's byte `o + 8`, `d` for an empty slice), its count, the evaluations. -/
abbrev evalArgs (S : SState) (o : Nat) (d : Sym) : Prop :=
  S.sp = .ptr 0 0 ∧
    S.reg .X0 = some (.ptr 0 152) ∧
    S.reg .X1 = some (.ite (.cmp .ult .W64 (.load 1 o 8) (.lit lit% (formCap + 1)))
      (.bin .add .W64 (.reg .X21) (.lit (o + 8))) d) ∧
    S.reg .X2 = some (.ite (.cmp .ult .W64 (.load 1 o 8) (.lit lit% (formCap + 1))) (.load 1 o 8) (.lit 0)) ∧
    S.reg .X3 = some (.bin .add .W64 (.reg .X27) (.lit 736)) ∧ S.reg .X4 = some (.reg .X28)

end

public section

theorem keeps_get {S : SState} {L : List XReg} (h : keeps S L = true) {r : XReg} (hr : r ∈ L) :
    S.reg r = some (.reg r) :=
  beq_iff_eq.mp (List.all_eq_true.mp h r hr)

theorem ok_b0 : (after b0 entryS).sp = .ptr 0 0 ∧ slotsOk (after b0 entryS) slots = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 272) ∧
    loadSym (after b0 entryS).mem 0 16 8 = .reg .X0 ∧
    loadSym (after b0 entryS).mem 0 24 8 = .reg .X2 ∧
    loadSym (after b0 entryS).mem 0 32 8 = .reg .X3 ∧
    loadSym (after b0 entryS).mem 0 40 8 = .reg .X4 ∧
    loadSym (after b0 entryS).mem 0 48 8 = .reg .X1 ∧
    (after b0 entryS).reg .X19 = some (.lit 0) ∧
    (after b0 entryS).reg .X20 = some (.reg .X7) ∧
    (after b0 entryS).reg .X21 = some (.reg .X6) ∧
    (after b0 entryS).reg .X22 = some (.reg .X5) ∧
    (after b0 entryS).reg .X24 = some (.lit 0) ∧
    (after b0 entryS).reg .X26 = some (.lit 8) ∧
    (after b0 entryS).reg .X27 = some (.load 0 272 8) ∧
    (after b0 entryS).reg .X29 = some (.lit 0) := by
  rw [Bus.after_eq run_b0]; decide

theorem ok_b1 : (after b1 tabS).sp = .ptr 0 0 ∧ (after b1 tabS).mem = [] ∧
    keeps (after b1 tabS) [.X19, .X20, .X21, .X22, .X24, .X26, .X27, .X29] = true ∧
    (after b1 tabS).reg .X28 = some (.load 1 8 8) := by
  rw [Bus.after_eq run_b1]; decide

theorem ok_b2 : (after b2 evS).sp = .ptr 0 0 ∧
    (after b2 evS).mem = [⟨1, 728, 8, .reg .X28⟩] ∧ keeps (after b2 evS) cs = true ∧
    (after b2 evS).reg .X0 = some (.load 0 48 8) ∧
    (after b2 evS).reg .X1 = some (.bin .add .W64 (.reg .X27) (.lit 736)) ∧
    (after b2 evS).reg .X2 = some (.reg .X28) := by
  rw [Bus.after_eq run_b2]; decide

theorem ok_b3 : (after b3 sF).sp = .ptr 0 0 ∧ (after b3 sF).mem = [] ∧
    keeps (after b3 sF) cs = true := by
  rw [Bus.after_eq run_b3]; decide

theorem ok_b4 : evalArgs (after b4 formS) 0 (.lit 8) ∧ (after b4 formS).mem = [] ∧
    keeps (after b4 formS) (.X23 :: lr) = true := by
  rw [Bus.after_eq run_b4]; decide

theorem ok_b5 : evalArgs (after b5 formS) lit% formBufBytes (.reg .X25) ∧
    (after b5 formS).mem = [⟨0, 72, 8, .load 0 168 8⟩, ⟨0, 64, 8, .load 0 160 8⟩,
      ⟨0, 56, 8, .load 0 152 8⟩] ∧
    keeps (after b5 formS) (.X23 :: lr) = true := by
  rw [Bus.after_eq run_b5]; decide

theorem ok_b6 : evalArgs (after b6 formS) lit% (2 * formBufBytes) (.reg .X25) ∧
    (after b6 formS).mem = [⟨0, 96, 8, .load 0 168 8⟩, ⟨0, 88, 8, .load 0 160 8⟩,
      ⟨0, 80, 8, .load 0 152 8⟩] ∧
    keeps (after b6 formS) lr = true ∧ (after b6 formS).reg .X23 = some (.ptr 0 56) := by
  rw [Bus.after_eq run_b6]; decide

theorem ok_b7 : (after b7 dotFormsS).sp = .ptr 0 0 ∧
    (after b7 dotFormsS).mem = [⟨0, 120, 8, .load 0 168 8⟩, ⟨0, 112, 8, .load 0 160 8⟩,
      ⟨0, 104, 8, .load 0 152 8⟩] ∧
    keeps (after b7 dotFormsS) lr = true ∧
    (after b7 dotFormsS).reg .X0 = some (.ptr 0 152) ∧
    (after b7 dotFormsS).reg .X1 = some (.load 0 24 8) ∧
    (after b7 dotFormsS).reg .X2 = some (.lit 3) ∧
    (after b7 dotFormsS).reg .X3 = some (.ptr 0 56) ∧
    (after b7 dotFormsS).reg .X4 = some (.lit 3) := by
  rw [Bus.after_eq run_b7]; decide

theorem ok_b8 : (after b8 sF).sp = .ptr 0 0 ∧ (after b8 sF).mem = [] ∧
    keeps (after b8 sF) cs = true ∧
    (after b8 sF).reg .X0 = some (.ptr 0 128) ∧
    (after b8 sF).reg .X1 = some (.reg .X20) ∧
    (after b8 sF).reg .X2 = some (.ptr 0 152) := by
  rw [Bus.after_eq run_b8]; decide

theorem ok_b9 : (after b9 ptS).sp = .ptr 0 0 ∧
    (after b9 ptS).mem = [⟨1, 0, 8, .lit 0⟩] ∧
    keeps (after b9 ptS) [.X19, .X20, .X21, .X24, .X26, .X27, .X29] = true ∧
    (after b9 ptS).reg .X0 = some (.reg .X27) ∧
    (after b9 ptS).reg .X1 = some (.load 0 32 8) ∧
    (after b9 ptS).reg .X2 = some (.ite (.cmp .ult .W64 (.load 2 0 8) (.load 0 40 8))
      (.load 2 0 8) (.load 0 40 8)) ∧
    (after b9 ptS).reg .X22 = some (.bin .add .W64 (.reg .X22) (.lit 8)) ∧
    (after b9 ptS).reg .X28 = some (.load 0 128 8) ∧
    (after b9 ptS).reg .X23 = some (.load 0 136 8) ∧
    (after b9 ptS).reg .X25 = some (.load 0 144 8) := by
  rw [Bus.after_eq run_b9]; decide

theorem ok_b10 : (after b10 sF).sp = .ptr 0 0 ∧ (after b10 sF).mem = [] ∧
    keeps (after b10 sF) cs = true := by
  rw [Bus.after_eq run_b10]; decide

theorem ok_b11 : (after b11 sF).sp = .ptr 0 0 ∧ (after b11 sF).mem = [] ∧
    (after b11 sF).reg .X19 = some (.bin .eor .W64 (.reg .X28) (.reg .X19)) ∧
    (after b11 sF).reg .X20 = some (.bin .add .W64 (.reg .X20) (.lit 24)) ∧
    (after b11 sF).reg .X21 = some (.bin .add .W64 (.reg .X21) (.lit lit% (3 * formBufBytes))) ∧
    (after b11 sF).reg .X22 = some (.reg .X22) ∧
    (after b11 sF).reg .X24 = some (.bin .eor .W64 (.reg .X23) (.reg .X24)) ∧
    (after b11 sF).reg .X26 = some (.bin .add .W64 (.reg .X26) (.lit 32)) ∧
    (after b11 sF).reg .X27 = some (.bin .add .W64 (.reg .X27) (.lit lit% tableEvalBytes)) ∧
    (after b11 sF).reg .X29 = some (.bin .eor .W64 (.reg .X25) (.reg .X29)) := by
  rw [Bus.after_eq run_b11]; decide

theorem ok_b12 : (after b12 outS).sp = .ptr 0 0 ∧
    (∀ w ∈ (after b12 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    loadSym (after b12 outS).mem 1 0 8 = .lit 1 ∧
    loadSym (after b12 outS).mem 1 8 8 = .reg .X19 ∧
    loadSym (after b12 outS).mem 1 16 8 = .reg .X24 ∧
    loadSym (after b12 outS).mem 1 24 8 = .reg .X29 := by
  rw [Bus.after_eq run_b12]; decide

theorem ok_b13 : (after b13 outS).sp = .ptr 0 0 ∧
    (after b13 outS).mem = [⟨1, 0, 8, .lit 0⟩] := by
  rw [Bus.after_eq run_b13]; decide

theorem ok_b14 : exitOk (after b14 sF) 272 slots [] = true ∧ (after b14 sF).mem = [] := by
  rw [Bus.after_eq run_b14]; decide

/-! ## Places and labels -/

variable [Host] {k : Nat}

theorem addr_eq {a b : Nat} (h : a = b) : Host.addrOf a = Host.addrOf b := by rw [h]

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + b8Offset) :=
  b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb9 (hp : Placed code k) : b9.IsInfixAt Host.prog (k + b9Offset) :=
  b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb10 (hp : Placed code k) : b10.IsInfixAt Host.prog (k + b10Offset) :=
  b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb11 (hp : Placed code k) : b11.IsInfixAt Host.prog (k + b11Offset) :=
  b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb12 (hp : Placed code k) : b12.IsInfixAt Host.prog (k + b12Offset) :=
  b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb13 (hp : Placed code k) : b13.IsInfixAt Host.prog (k + b13Offset) :=
  b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb14 (hp : Placed code k) : b14.IsInfixAt Host.prog (k + b14Offset) :=
  b14_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) :
    Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label (j := entryOffset) entry_at
theorem lbl_1 (hp : Placed code k) : Labels.label label_1 = Host.addrOf (k + b1Offset) :=
  hp.label (j := b1Offset) label_1_at
theorem lbl_6 (hp : Placed code k) : Labels.label label_6 = Host.addrOf (k + b13Offset) :=
  hp.label (j := b13Offset) label_6_at
theorem lbl_7 (hp : Placed code k) : Labels.label label_7 = Host.addrOf (k + b14Offset) :=
  hp.label (j := b14Offset) label_7_at

end

end NativeRustcVmArm.Tables.TableTerms
