module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf
public import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `Rows::leaf`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the 40-byte frame (R15 to RBX pushed at offsets `32` to `0`) and the return address.
A block reads or writes, as region 1 (and 2), the bytes it touches:

- `entryS` at `b0` (the positions' count), `b1` (the prologue), RSP at the entry's offset `40`;
  region 1 the `Rows` (RDI);
- `retS40` at `b5` (no positions: return `None` before the prologue);
- `regS`, registers only, RSP at offset `0`;
- `scanS` at `b2`: position `R8` (`scanAddr`) against RSI;
- `rowsS` at `b6` (the row and zero counts), `b8` (the row's end), `b26` (the bytes' address);
- `pairS` at `b30`, `b36`: words `i`, `i + 1` of the output (R14);
- `copyS` at `b33`: word `i` of the output and the row's word `i - zeros` (`a33`);
- `nextS` at `b38`: the row's word `i + 1 - zeros` (`a38`);
- `tailS` at `b44`: the row's last word read (`a44`); `storeS` at `b46`: the output's last word.
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(32, .r15), (24, .r14), (16, .r13), (8, .r12), (0, .rbx)]

def entryS : SState := init [48, 48] [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)]
def retS40 : SState := init [48] [(.rsp, .ptr 0 40)]
def regS : SState := init [48] [(.rsp, .ptr 0 0)]

/-- Position `R8`'s address. -/
def scanAddr : Sym := .bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r8) (.lit 8))
def scanS : SState := init [48, 8] [(.rsp, .ptr 0 0)] (aliases := [(scanAddr, (1, 0))])
def rowsS : SState := init [48, 48] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]
def pairS : SState := init [48, 16] [(.rsp, .ptr 0 0), (.r14, .ptr 1 0)]

/-- The row's word `RDI - zeros`, as `b33` addresses it. -/
def a33 : Sym := .bin .add .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rdi) (.lit 8)))
  (.lit 18446744073709551608)
def copyS : SState :=
  init [48, 16, 8] [(.rsp, .ptr 0 0), (.r14, .ptr 1 0)] (aliases := [(a33, (2, 0))])

/-- The row's word `RDI + 1 - zeros`, as `b38` addresses it. -/
def a38 : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rdi) (.lit 8))
def nextS : SState := init [48, 8] [(.rsp, .ptr 0 0)] (aliases := [(a38, (1, 0))])

/-- The row's word at byte `RDI` of it, as `b44` addresses it. -/
def a44 : Sym := .bin .add .W64 (.bin .add .W64 (.bin .sub .W64 (.reg .r11) (.reg .r9)) (.reg .rdx))
  (.reg .rdi)
def tailS : SState := init [48, 8] [(.rsp, .ptr 0 0)] (aliases := [(a44, (1, 0))])
def storeS : SState := init [48, 8] [(.rsp, .ptr 0 0), (.r12, .ptr 1 0)]

/-- What a block keeps: the frame, and the registers outside `rs`. -/
def RegsOk (S S' : SState) (rs : List Reg64) : Prop :=
  MidOk 40 0 slots S' = true ∧ S'.mem = [] ∧
    ∀ r ∈ allRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List Reg64) : Decidable (RegsOk S S' rs) := by
  unfold RegsOk; infer_instance

/-- A block writing only region 1 in `[lo, hi)`, the frame kept. -/
def WritesOk (S S' : SState) (rs : List Reg64) (lo hi : Nat) : Prop :=
  MidOk 40 0 slots S' = true ∧ (∀ w ∈ S'.mem, w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) ∧
    ∀ r ∈ allRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List Reg64) (lo hi : Nat) : Decidable (WritesOk S S' rs lo hi) := by
  unfold WritesOk; infer_instance

/-- `R8 · (R9 << 3)`. -/
def kr : Sym := .bin .mul .W64 (.reg .r8) (.bin .shl .W64 (.reg .r9) (.lit 3))

/-- `L < k · 8 row`, the borrow of the row's end. -/
def borrow8 : SBool := .cmp .ult .W64 (.load 1 8 8) kr

/-- The flag byte `b8` tests: the borrow or the product's overflow. -/
def flag8 : Sym :=
  .bin .merge .W8 (.bin .merge .W8 kr (.ite borrow8 (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 kr (.ite borrow8 (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .mulhi .W64 (.reg .r8) (.bin .shl .W64 (.reg .r9) (.lit 3)))
        (.ite (.cmp .mulC .W64 (.reg .r8) (.bin .shl .W64 (.reg .r9) (.lit 3))) (.lit 1) (.lit 0))))

/-- `row + zeros`. -/
def width : Sym := .bin .add .W64 (.load 1 32 8) (.load 1 40 8)

/-- `R11 - R10 · 8 - R9`. -/
def startS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .r11) (.bin .mul .W64 (.reg .r10) (.lit 8)))
  (.reg .r9)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 scanS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 retS40
sym_block run_b6 := exec b6 rowsS
sym_block run_b7 := exec b7 regS
sym_block run_b8 := exec b8 rowsS
sym_block run_b17 := exec b17 regS
sym_block run_b18 := exec b18 regS
sym_block run_b26 := exec b26 rowsS
sym_block run_b27 := exec b27 regS
sym_block run_b29 := exec b29 regS
sym_block run_b30 := exec b30 pairS
sym_block run_b31 := exec b31 regS
sym_block run_b32 := exec b32 regS
sym_block run_b33 := exec b33 copyS
sym_block run_b34 := exec b34 regS
sym_block run_b36 := exec b36 pairS
sym_block run_b37 := exec b37 regS
sym_block run_b38 := exec b38 nextS
sym_block run_b39 := exec b39 regS
sym_block run_b40 := exec b40 regS
sym_block run_b41 := exec b41 regS
sym_block run_b42 := exec b42 regS
sym_block run_b43 := exec b43 regS
sym_block run_b44 := exec b44 tailS
sym_block run_b45 := exec b45 regS
sym_block run_b46 := exec b46 storeS
sym_block run_b47 := exec b47 regS

/-! ## Exits and effects -/

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0)) label_5) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : keeps entryS (after b0 entryS) = true ∧ (after b0 entryS).mem = [] ∧
    (after b0 entryS).reg .rcx = some (.load 1 24 8) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → (after b0 entryS).reg r = entryS.reg r := by
  decide +kernel

public theorem exit_b5 : exec b5 retS40 = some (after b5 retS40, .ret (.load 0 40 8)) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : EpiOk 40 [] (after b5 retS40) = true ∧ (after b5 retS40).mem = [] ∧
    (after b5 retS40).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem exit_b1 : exec b1 entryS = some (after b1 entryS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : ProOk 40 0 slots (after b1 entryS) = true ∧
    (∀ w ∈ (after b1 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b1 entryS).reg .rax = some (.lit 0) ∧
    (after b1 entryS).reg .rcx = some (.bin .shl .W64 (.reg .rcx) (.lit 3)) ∧
    (after b1 entryS).reg .r8 = some (.lit 0) ∧
    (after b1 entryS).reg .r9 = some (.load 1 16 8) ∧
    (after b1 entryS).reg .rdi = some (.ptr 1 0) ∧
    (after b1 entryS).reg .rsi = some (.reg .rsi) ∧
    (after b1 entryS).reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem exit_b2 : exec b2 scanS = some (after b2 scanS, .cond
    (.cmp .eq .W64 (.load 1 0 8) (.reg .rsi)) label_6) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 40 0 slots (after b2 scanS) = true ∧ (after b2 scanS).mem = [] ∧
    ∀ r ∈ allRegs, (after b2 scanS).reg r = scanS.reg r := by
  decide +kernel

public theorem exit_b3 : exec b3 regS = some (after b3 regS, .cond
    (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.reg .rcx)) (.lit 0)))
    label_2) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : RegsOk regS (after b3 regS) [.rcx, .r8] ∧
    (after b3 regS).reg .rcx = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rcx)) ∧
    (after b3 regS).reg .r8 = some (.bin .add .W64 (.reg .r8) (.lit 1)) := by
  decide +kernel

public theorem exit_b4 : exec b4 regS = some (after b4 regS, .jump label_41) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : RegsOk regS (after b4 regS) [] := by decide +kernel

public theorem exit_b6 : exec b6 rowsS = some (after b6 rowsS, .cond
    (.and (.not (.cmp .ult .W64 width (.lit 64))) (.not (.cmp .eq .W64 width (.lit 64))))
    label_13) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : MidOk 40 0 slots (after b6 rowsS) = true ∧ (after b6 rowsS).mem = [] ∧
    (after b6 rowsS).reg .rcx = some width ∧ (after b6 rowsS).reg .r9 = some (.load 1 32 8) ∧
    (after b6 rowsS).reg .r10 = some (.load 1 40 8) ∧
    ∀ r ∈ allRegs, [Reg64.rcx, .r9, .r10].contains r = false →
      (after b6 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b7 : exec b7 regS = some (after b7 regS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)) label_14) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : RegsOk regS (after b7 regS) [.rax] ∧
    (after b7 regS).reg .rax = some (.lit 1) := by
  decide +kernel

public theorem exit_b17 : exec b17 regS = some (after b17 regS, .jump label_41) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : RegsOk regS (after b17 regS) [.rcx] ∧
    (after b17 regS).reg .rcx = some (.lit 0) := by
  decide +kernel

public theorem exit_b8 : exec b8 rowsS = some (after b8 rowsS, .cond
    (.not (.cmp .eq .W8 flag8 (.lit 1))) label_15) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
public theorem ok_b8 : MidOk 40 0 slots (after b8 rowsS) = true ∧ (after b8 rowsS).mem = [] ∧
    (after b8 rowsS).reg .rbx =
      some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rcx) (.lit 8))) ∧
    (after b8 rowsS).reg .rsi =
      some (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .rcx) (.lit 8))) ∧
    (after b8 rowsS).reg .r9 = some (.bin .shl .W64 (.reg .r9) (.lit 3)) ∧
    (after b8 rowsS).reg .r11 = some (.bin .sub .W64 (.load 1 8 8) kr) ∧
    (after b8 rowsS).reg .r12 = some (.reg .rdx) ∧
    ∀ r ∈ allRegs, [Reg64.rax, .rbx, .rdx, .rsi, .r9, .r11, .r12].contains r = false →
      (after b8 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b18 : exec b18 regS = some (after b18 regS, .cond
    (.not (.cmp .ult .W64 (.reg .r11) (.reg .r9))) label_20) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : RegsOk regS (after b18 regS) [.r8] ∧
    (after b18 regS).reg .r8 =
      some (.bin .add .W64 (.bin .shr .W64 (.reg .rsi) (.lit 3)) (.lit 1)) := by
  decide +kernel

public theorem exit_b26 : exec b26 rowsS = some (after b26 rowsS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) label_34) :=
  run_b26.trans (by rw [after_eq run_b26])
public theorem ok_b26 : MidOk 40 0 slots (after b26 rowsS) = true ∧ (after b26 rowsS).mem = [] ∧
    (after b26 rowsS).reg .rax = some (.lit 1) ∧ (after b26 rowsS).reg .rdx = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, [Reg64.rax, .rdx].contains r = false →
      (after b26 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b27 : exec b27 regS = some (after b27 regS, .jump label_24) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : RegsOk regS (after b27 regS) [.rbx, .rdi, .r8, .r13, .r15] ∧
    (after b27 regS).reg .rbx = some (.un .neg .W64 (.bin .mul .W64 (.reg .r10) (.lit 8))) ∧
    (after b27 regS).reg .r8 = some (.bin .and .W64 (.reg .r8) (.lit 18446744073709551614)) ∧
    (after b27 regS).reg .r13 = some (.lit 0) ∧
    (after b27 regS).reg .r15 = some (.bin .add .W64 (.lit 8) (.bin .add .W64 startS (.reg .rdx))) := by
  decide +kernel

public theorem exit_b29 : exec b29 regS = some (after b29 regS, .fall) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : RegsOk regS (after b29 regS) [.r12] ∧
    (after b29 regS).reg .r12 = some (.lit 0) := by
  decide +kernel

public theorem exit_b30 : exec b30 pairS = some (after b30 pairS, .cond
    (.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.reg .r8)) label_32) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : WritesOk pairS (after b30 pairS) [.rbx, .r12, .r13] 8 16 ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b30 pairS).mem = some (.reg .r12, t)) ∧
    (after b30 pairS).reg .rbx = some (.bin .add .W64 (.lit 16) (.reg .rbx)) ∧
    (after b30 pairS).reg .r12 = some (.ptr 1 16) ∧
    (after b30 pairS).reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) := by
  decide +kernel

public theorem exit_b31 : exec b31 regS = some (after b31 regS, .cond
    (.cmp .ult .W64 (.reg .r13) (.reg .r10)) label_25) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem ok_b31 : RegsOk regS (after b31 regS) [.rdi, .r14] ∧
    (after b31 regS).reg .rdi = some (.reg .r13) ∧ (after b31 regS).reg .r14 = some (.reg .r12) := by
  decide +kernel

public theorem exit_b32 : exec b32 regS = some (after b32 regS, .cond
    (.or (.cmp .ult .W64 (.reg .r9) (.reg .rbx)) (.cmp .eq .W64 (.reg .r9) (.reg .rbx))) label_25) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b32 : RegsOk regS (after b32 regS) [] := by decide +kernel

public theorem exit_b33 : exec b33 copyS = some (after b33 copyS, .cond
    (.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r10)) label_22) :=
  run_b33.trans (by rw [after_eq run_b33])
public theorem ok_b33 : WritesOk copyS (after b33 copyS) [.r12, .r13] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b33 copyS).mem = some (.load 2 0 8, t)) ∧
    (after b33 copyS).reg .r12 = some (.load 2 0 8) ∧
    (after b33 copyS).reg .r13 = some (.bin .add .W64 (.reg .rdi) (.lit 1)) := by
  decide +kernel

public theorem exit_b34 : exec b34 regS = some (after b34 regS, .jump label_29) :=
  run_b34.trans (by rw [after_eq run_b34])
public theorem ok_b34 : RegsOk regS (after b34 regS) [] := by decide +kernel

public theorem exit_b36 : exec b36 pairS = some (after b36 pairS, .cond
    (.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r10)) label_22) :=
  run_b36.trans (by rw [after_eq run_b36])
public theorem ok_b36 : WritesOk pairS (after b36 pairS) [.r12, .r13] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b36 pairS).mem = some (.lit 0, t)) ∧
    (after b36 pairS).reg .r12 = some (.lit 0) ∧
    (after b36 pairS).reg .r13 = some (.bin .add .W64 (.reg .rdi) (.lit 1)) := by
  decide +kernel

public theorem exit_b37 : exec b37 regS = some (after b37 regS, .cond
    (.or (.cmp .ult .W64 (.reg .r9) (.bin .add .W64 (.reg .rbx) (.lit 8)))
      (.cmp .eq .W64 (.reg .r9) (.bin .add .W64 (.reg .rbx) (.lit 8)))) label_22) :=
  run_b37.trans (by rw [after_eq run_b37])
public theorem ok_b37 : RegsOk regS (after b37 regS) [.r12] := by decide +kernel

public theorem exit_b38 : exec b38 nextS = some (after b38 nextS, .jump label_23) :=
  run_b38.trans (by rw [after_eq run_b38])
public theorem ok_b38 : MidOk 40 0 slots (after b38 nextS) = true ∧ (after b38 nextS).mem = [] ∧
    (after b38 nextS).reg .r12 = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, r ≠ .r12 → (after b38 nextS).reg r = nextS.reg r := by
  decide +kernel

public theorem exit_b39 : exec b39 regS = some (after b39 regS, .cond
    (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rsi) (.lit 8)) (.lit 0))) label_41) :=
  run_b39.trans (by rw [after_eq run_b39])
public theorem ok_b39 : RegsOk regS (after b39 regS) [] := by decide +kernel

public theorem exit_b40 : exec b40 regS = some (after b40 regS, .jump label_35) :=
  run_b40.trans (by rw [after_eq run_b40])
public theorem ok_b40 : RegsOk regS (after b40 regS) [.rdi, .r12, .r14] ∧
    (after b40 regS).reg .rdi = some (.bin .add .W64 (.lit 2) (.reg .rdi)) ∧
    (after b40 regS).reg .r12 = some (.bin .add .W64 (.lit 16) (.reg .r14)) := by
  decide +kernel

public theorem exit_b41 : exec b41 regS = some (after b41 regS, .fall) :=
  run_b41.trans (by rw [after_eq run_b41])
public theorem ok_b41 : RegsOk regS (after b41 regS) [.rdi] ∧
    (after b41 regS).reg .rdi = some (.lit 0) := by
  decide +kernel

public theorem exit_b42 : exec b42 regS = some (after b42 regS, .cond
    (.cmp .ult .W64 (.reg .rdi) (.reg .r10)) label_39) :=
  run_b42.trans (by rw [after_eq run_b42])
public theorem ok_b42 : RegsOk regS (after b42 regS) [.rdi] ∧
    (after b42 regS).reg .rdi = some (.bin .sub .W64 (.reg .rdi) (.reg .r10)) := by
  decide +kernel

public theorem exit_b43 : exec b43 regS = some (after b43 regS, .cond
    (.or (.cmp .ult .W64 (.reg .r9) (.bin .shl .W64 (.reg .rdi) (.lit 3)))
      (.cmp .eq .W64 (.reg .r9) (.bin .shl .W64 (.reg .rdi) (.lit 3)))) label_39) :=
  run_b43.trans (by rw [after_eq run_b43])
public theorem ok_b43 : RegsOk regS (after b43 regS) [.rdi] ∧
    (after b43 regS).reg .rdi = some (.bin .shl .W64 (.reg .rdi) (.lit 3)) := by
  decide +kernel

public theorem exit_b44 : exec b44 tailS = some (after b44 tailS, .jump label_40) :=
  run_b44.trans (by rw [after_eq run_b44])
public theorem ok_b44 : MidOk 40 0 slots (after b44 tailS) = true ∧ (after b44 tailS).mem = [] ∧
    (after b44 tailS).reg .rdx = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, r ≠ .rdx → r ≠ .r11 → (after b44 tailS).reg r = tailS.reg r := by
  decide +kernel

public theorem exit_b45 : exec b45 regS = some (after b45 regS, .fall) :=
  run_b45.trans (by rw [after_eq run_b45])
public theorem ok_b45 : RegsOk regS (after b45 regS) [.rdx] ∧
    (after b45 regS).reg .rdx = some (.lit 0) := by
  decide +kernel

public theorem exit_b46 : exec b46 storeS = some (after b46 storeS, .fall) :=
  run_b46.trans (by rw [after_eq run_b46])
public theorem ok_b46 : WritesOk storeS (after b46 storeS) [] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b46 storeS).mem = some (.reg .rdx, t)) := by
  decide +kernel

public theorem exit_b47 : exec b47 regS = some (after b47 regS, .ret (.load 0 40 8)) :=
  run_b47.trans (by rw [after_eq run_b47])
public theorem ok_b47 : EpiOk 40 slots (after b47 regS) = true ∧ (after b47 regS).mem = [] ∧
    (after b47 regS).reg .rdx = some (.reg .rcx) ∧ (after b47 regS).reg .rax = some (.reg .rax) := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.RowsLeaf
