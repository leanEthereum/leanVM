module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableTerms.Names
public import NativeRustcVmArm.Tables.TableTerms.Lemmas

/-!
# `table_terms`: what its blocks do

Each block's result as the proofs read it (`ok_b<k>`, checked on the executor's literal results),
the blocks' lengths and places, the labels.
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableTerms
open NativeRustcVmArm.Ring
open NativeRustcVmArm.Bus (after)

@[expose] public section

/-- `TABLES`' label. -/
abbrev tablesL : Label := NativeRustcVmArm.Vm.Symbols.rodata10Label

/-- All callee-saved registers but X30. -/
abbrev cs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

/-- Registers a block keeps. -/
def keeps (S : SState) (L : List XReg) : Bool := L.all fun r ↦ S.reg r == some (.reg r)

end

public section

theorem keeps_get {S : SState} {L : List XReg} (h : keeps S L = true) {r : XReg} (hr : r ∈ L) :
    S.reg r = some (.reg r) :=
  beq_iff_eq.mp (List.all_eq_true.mp h r hr)

theorem ok_b0 : (after b0 entryS).sp = .ptr 0 0 ∧ slotsOk (after b0 entryS) slots = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 384) ∧
    loadSym (after b0 entryS).mem 0 16 8 = .reg .X0 ∧
    loadSym (after b0 entryS).mem 0 24 8 = .reg .X2 ∧
    loadSym (after b0 entryS).mem 0 32 8 = .reg .X3 ∧
    loadSym (after b0 entryS).mem 0 40 8 = .reg .X4 ∧
    loadSym (after b0 entryS).mem 0 48 8 = .reg .X5 ∧
    loadSym (after b0 entryS).mem 0 56 8 = .reg .X1 ∧
    loadSym (after b0 entryS).mem 0 80 8 = .load 0 384 8 ∧
    loadSym (after b0 entryS).mem 0 88 8 = .reg .X6 ∧
    (after b0 entryS).reg .X19 = some (.bin .add .W64 (.label tablesL) (.lit 8)) ∧
    (after b0 entryS).reg .X26 = some (.bin .add .W64 (.label tablesL) (.lit 8)) ∧
    (after b0 entryS).reg .X20 = some (.reg .X7) ∧
    (after b0 entryS).reg .X21 = some (.lit 0) ∧
    (after b0 entryS).reg .X23 = some (.lit 0) ∧
    (after b0 entryS).reg .X24 = some (.lit 0) ∧
    (after b0 entryS).reg .X25 = some (.lit 0) ∧
    (after b0 entryS).reg .X27 = some (.load 0 392 8) ∧
    (after b0 entryS).reg .X28 = some (.lit 240) := by
  rw [Bus.after_eq run_b0]; decide

theorem ok_b1 : (after b1 tabS).sp = .ptr 0 0 ∧ (after b1 tabS).mem = [] ∧
    keeps (after b1 tabS) [.X19, .X20, .X21, .X23, .X24, .X25, .X27, .X28] = true ∧
    (after b1 tabS).reg .X26 = some (.bin .add .W64 (.reg .X26) (.lit 40)) ∧
    (after b1 tabS).reg .X29 = some (.load 1 8 8) := by
  rw [Bus.after_eq run_b1]; decide

theorem ok_b2 : (after b2 evS).sp = .ptr 0 0 ∧
    (after b2 evS).mem = [⟨1, 728, 8, .reg .X29⟩] ∧ keeps (after b2 evS) cs = true ∧
    (after b2 evS).reg .X0 = some (.load 0 56 8) ∧
    (after b2 evS).reg .X1 = some (.bin .add .W64 (.reg .X27) (.lit 736)) ∧
    (after b2 evS).reg .X2 = some (.reg .X29) := by
  rw [Bus.after_eq run_b2]; decide

theorem ok_b3 : (after b3 sF).sp = .ptr 0 0 ∧ (after b3 sF).mem = [] ∧
    keeps (after b3 sF) cs = true := by
  rw [Bus.after_eq run_b3]; decide

theorem ok_b4 : (after b4 tab19S).sp = .ptr 0 0 ∧
    wok (after b4 tab19S) [384, 40] [false, false] = true ∧
    fok (after b4 tab19S) [16, 24, 32, 40, 48, 56, 80, 88] = true ∧
    loadSym (after b4 tab19S).mem 0 64 8 = .reg .X24 ∧
    loadSym (after b4 tab19S).mem 0 72 8 = .reg .X23 ∧
    loadSym (after b4 tab19S).mem 0 96 8 = .lit 0 ∧
    loadSym (after b4 tab19S).mem 0 104 8 = .lit 0 ∧
    loadSym (after b4 tab19S).mem 0 112 8 = .lit 0 ∧
    loadSym (after b4 tab19S).mem 0 120 8 = .lit 0 ∧
    loadSym (after b4 tab19S).mem 0 128 8 = .lit 0 ∧
    loadSym (after b4 tab19S).mem 0 136 8 = .lit 0 ∧
    keeps (after b4 tab19S) cs = true ∧
    (after b4 tab19S).reg .X0 = some (.load 1 0 8) ∧
    (after b4 tab19S).reg .X1 = some (.bin .add .W64 (.reg .X27) (.lit 736)) ∧
    (after b4 tab19S).reg .X2 = some (.reg .X29) ∧
    (after b4 tab19S).reg .X3 = some (.ptr 0 96) := by
  rw [Bus.after_eq run_b4]; decide

/-- The suffix of the constraint powers selected by the cursor. -/
abbrev cpS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.reg .X25) (.lit 2)))
      (.not (.cmp .eq .W64 (.reg .X25) (.lit 2))))
    (.lit 8) (.bin .add .W64 (.bin .mul .W64 (.reg .X25) (.lit 24)) (.load 0 24 8))

/-- The available constraint powers after the cursor. -/
abbrev restS : Sym :=
  .ite (.cmp .ult .W64 (.lit 2) (.reg .X25)) (.lit 0) (.bin .sub .W64 (.lit 2) (.reg .X25))

theorem ok_b5 : (after b5 tab19S).sp = .ptr 0 0 ∧
    (after b5 tab19S).mem = [] ∧
    keeps (after b5 tab19S) [.X20, .X21, .X22, .X24, .X25, .X26, .X27, .X28, .X29] = true ∧
    (after b5 tab19S).reg .X0 = some (.ptr 0 144) ∧
    (after b5 tab19S).reg .X1 = some cpS ∧
    (after b5 tab19S).reg .X2 = some (.ite (.cmp .ult .W64 (.load 1 16 8) restS) (.load 1 16 8) restS) ∧
    (after b5 tab19S).reg .X3 = some (.ptr 0 96) ∧
    (after b5 tab19S).reg .X4 = some (.reg .X0) ∧
    (after b5 tab19S).reg .X19 = some (.load 1 16 8) ∧
    (after b5 tab19S).reg .X23 = some (.lit 8) := by
  rw [Bus.after_eq run_b5]; decide

/-- The out pointer and two slices passed to `evaluate`. -/
abbrev evalArgs (S : SState) (o : Nat) : Prop :=
  S.sp = .ptr 0 0 ∧
    S.reg .X0 = some (.ptr 0 264) ∧
    S.reg .X1 = some (.ite (.cmp .ult .W64 (.load 1 o 8) (.lit 248))
      (.bin .add .W64 (.reg .X20) (.lit (o + 8))) (.reg .X23)) ∧
    S.reg .X2 = some (.ite (.cmp .ult .W64 (.load 1 o 8) (.lit 248)) (.load 1 o 8) (.lit 0)) ∧
    S.reg .X3 = some (.bin .add .W64 (.reg .X27) (.lit 736)) ∧ S.reg .X4 = some (.reg .X29)

theorem ok_b6 : evalArgs (after b6 formS) 0 ∧
    wok (after b6 formS) [384, 23736] [false, false] = true ∧
    fok (after b6 formS) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 144, 152, 160] = true ∧
    keeps (after b6 formS) cs = true := by
  rw [Bus.after_eq run_b6]; decide

theorem ok_b7 : evalArgs (after b7 formS) 7912 ∧
    wok (after b7 formS) [384, 23736] [false, false] = true ∧
    fok (after b7 formS) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 144, 152, 160] = true ∧
    keeps (after b7 formS) cs = true ∧
    loadSym (after b7 formS).mem 0 168 8 = .load 0 264 8 ∧
    loadSym (after b7 formS).mem 0 176 8 = .load 0 272 8 ∧
    loadSym (after b7 formS).mem 0 184 8 = .load 0 280 8 := by
  rw [Bus.after_eq run_b7]; decide

theorem ok_b8 : evalArgs (after b8 formS) 15824 ∧
    wok (after b8 formS) [384, 23736] [false, false] = true ∧
    fok (after b8 formS) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 144, 152, 160, 168, 176, 184] = true ∧
    keeps (after b8 formS) [.X19, .X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29] = true ∧
    loadSym (after b8 formS).mem 0 192 8 = .load 0 264 8 ∧
    loadSym (after b8 formS).mem 0 200 8 = .load 0 272 8 ∧
    loadSym (after b8 formS).mem 0 208 8 = .load 0 280 8 ∧
    (after b8 formS).reg .X22 = some (.ptr 0 168) := by
  rw [Bus.after_eq run_b8]; decide

theorem ok_b9 : (after b9 dotFormsS).sp = .ptr 0 0 ∧
    wok (after b9 dotFormsS) [384] [false] = true ∧
    fok (after b9 dotFormsS) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 144, 152, 160, 168, 176, 184, 192, 200, 208] = true ∧
    keeps (after b9 dotFormsS) [.X19, .X20, .X21, .X25, .X26, .X27, .X28] = true ∧
    loadSym (after b9 dotFormsS).mem 0 216 8 = .load 0 264 8 ∧
    loadSym (after b9 dotFormsS).mem 0 224 8 = .load 0 272 8 ∧
    loadSym (after b9 dotFormsS).mem 0 232 8 = .load 0 280 8 ∧
    (after b9 dotFormsS).reg .X0 = some (.ptr 0 264) ∧
    (after b9 dotFormsS).reg .X1 = some (.load 0 32 8) ∧
    (after b9 dotFormsS).reg .X2 = some (.lit 3) ∧
    (after b9 dotFormsS).reg .X3 = some (.ptr 0 168) ∧
    (after b9 dotFormsS).reg .X4 = some (.lit 3) ∧
    (after b9 dotFormsS).reg .X23 = some (.load 0 144 8) ∧
    (after b9 dotFormsS).reg .X24 = some (.load 0 152 8) ∧
    (after b9 dotFormsS).reg .X29 = some (.load 0 160 8) := by
  rw [Bus.after_eq run_b9]; decide

theorem ok_b10 : (after b10 sF).sp = .ptr 0 0 ∧
    wok (after b10 sF) [384] [false] = true ∧
    fok (after b10 sF) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88] = true ∧
    keeps (after b10 sF) [.X19, .X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29] = true ∧
    (after b10 sF).reg .X0 = some (.ptr 0 264) ∧
    (after b10 sF).reg .X1 = some (.load 0 80 8) ∧
    (after b10 sF).reg .X2 = some (.ptr 0 240) ∧
    (after b10 sF).reg .X22 = some (.load 0 80 8) ∧
    loadSym (after b10 sF).mem 0 240 8 = .bin .eor .W64 (.load 0 264 8) (.reg .X23) ∧
    loadSym (after b10 sF).mem 0 248 8 = .bin .eor .W64 (.load 0 272 8) (.reg .X24) ∧
    loadSym (after b10 sF).mem 0 256 8 = .bin .eor .W64 (.load 0 280 8) (.reg .X29) := by
  rw [Bus.after_eq run_b10]; decide

theorem ok_b11 : (after b11 ptS).sp = .ptr 0 0 ∧
    wok (after b11 ptS) [384, 4024, 8] [false, true, false] = true ∧
    fok (after b11 ptS) [16, 24, 32, 40, 48, 56, 64, 72, 80] = true ∧
    loadSym (after b11 ptS).mem 0 88 8 = .bin .add .W64 (.load 0 88 8) (.lit 8) ∧
    loadSym (after b11 ptS).mem 1 0 8 = .lit 0 ∧
    keeps (after b11 ptS) [.X19, .X20, .X21, .X22, .X25, .X26, .X27, .X28] = true ∧
    (after b11 ptS).reg .X0 = some (.reg .X27) ∧
    (after b11 ptS).reg .X1 = some (.load 0 40 8) ∧
    (after b11 ptS).reg .X2 = some (.ite (.cmp .ult .W64 (.load 2 0 8) (.load 0 48 8))
      (.load 2 0 8) (.load 0 48 8)) ∧
    (after b11 ptS).reg .X29 = some (.load 0 264 8) ∧
    (after b11 ptS).reg .X23 = some (.load 0 272 8) ∧
    (after b11 ptS).reg .X24 = some (.load 0 280 8) := by
  rw [Bus.after_eq run_b11]; decide

theorem ok_b12 : (after b12 sF).sp = .ptr 0 0 ∧
    (after b12 sF).mem = [] ∧
    keeps (after b12 sF) cs = true := by
  rw [Bus.after_eq run_b12]; decide

theorem ok_b13 : (after b13 sF).sp = .ptr 0 0 ∧
    wok (after b13 sF) [384] [false] = true ∧
    fok (after b13 sF) [16, 24, 32, 40, 48, 56, 88] = true ∧
    loadSym (after b13 sF).mem 0 80 8 = .bin .add .W64 (.reg .X22) (.lit 24) ∧
    keeps (after b13 sF) [.X26] = true ∧
    (after b13 sF).reg .X19 = some (.reg .X26) ∧
    (after b13 sF).reg .X20 = some (.bin .add .W64 (.reg .X20) (.lit 23736)) ∧
    (after b13 sF).reg .X21 = some (.bin .eor .W64 (.reg .X24) (.reg .X21)) ∧
    (after b13 sF).reg .X23 = some (.bin .eor .W64 (.reg .X29) (.load 0 72 8)) ∧
    (after b13 sF).reg .X24 = some (.bin .eor .W64 (.reg .X23) (.load 0 64 8)) ∧
    (after b13 sF).reg .X25 = some (.bin .add .W64 (.reg .X19) (.reg .X25)) ∧
    (after b13 sF).reg .X27 = some (.bin .add .W64 (.reg .X27) (.lit 4024)) ∧
    (after b13 sF).reg .X28 = some (.bin .sub .W64 (.reg .X28) (.lit 40)) := by
  rw [Bus.after_eq run_b13]; decide

theorem ok_b14 : (after b14 outS).sp = .ptr 0 0 ∧
    wok (after b14 outS) [384, 32] [false, true] = true ∧
    keeps (after b14 outS) cs = true ∧
    (∀ w ∈ (after b14 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    loadSym (after b14 outS).mem 1 0 8 = .lit 1 ∧
    loadSym (after b14 outS).mem 1 8 8 = .reg .X23 ∧
    loadSym (after b14 outS).mem 1 16 8 = .reg .X24 ∧
    loadSym (after b14 outS).mem 1 24 8 = .reg .X21 := by
  rw [Bus.after_eq run_b14]; decide

theorem ok_b15 : (after b15 outS).sp = .ptr 0 0 ∧
    wok (after b15 outS) [384, 32] [false, true] = true ∧
    keeps (after b15 outS) cs = true ∧
    loadSym (after b15 outS).mem 1 0 8 = .lit 0 := by
  rw [Bus.after_eq run_b15]; decide

theorem ok_b16 : exitOk (after b16 sF) 384 slots [] = true ∧ (after b16 sF).mem = [] := by
  rw [Bus.after_eq run_b16]; decide

/-! ## Places and labels -/


variable [Host] {k : Nat}

theorem addr_eq {a b : Nat} (h : a = b) : Host.addrOf a = Host.addrOf b := by rw [h]

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b0Offset) :=
  b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b1Offset) :=
  b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b2Offset) :=
  b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b4Offset) :=
  b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b5Offset) :=
  b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b6Offset) :=
  b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b7Offset) :=
  b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b8Offset) :=
  b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb9 (hp : Placed code k) : b9.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b9Offset) :=
  b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb10 (hp : Placed code k) : b10.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b10Offset) :=
  b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb11 (hp : Placed code k) : b11.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b11Offset) :=
  b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb12 (hp : Placed code k) : b12.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b12Offset) :=
  b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb13 (hp : Placed code k) : b13.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b13Offset) :=
  b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb14 (hp : Placed code k) : b14.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b14Offset) :=
  b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb15 (hp : Placed code k) : b15.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b15Offset) :=
  b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb16 (hp : Placed code k) : b16.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.TableTerms.b16Offset) :=
  b16_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.TableTerms.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.TableTerms.entryOffset) NativeRustcVmArm.Vm.TableTerms.entry_at
theorem lbl_1 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.TableTerms.label_1 = Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b1Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.TableTerms.b1Offset) NativeRustcVmArm.Vm.TableTerms.label_1_at
theorem lbl_6 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.TableTerms.label_6 = Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b15Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.TableTerms.b15Offset) NativeRustcVmArm.Vm.TableTerms.label_6_at
theorem lbl_7 (hp : Placed code k) : Labels.label NativeRustcVmArm.Vm.TableTerms.label_7 = Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b16Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.TableTerms.b16Offset) NativeRustcVmArm.Vm.TableTerms.label_7_at

end

end NativeRustcVmArm.Tables.TableTerms
