module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf
public import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `Rows::leaf`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the 24-byte frame (R15, R14 and RBX pushed at offsets `16` to `0`) and the return
address. A block reads or writes, as region 1 (and 2), the bytes it touches:

- `entryS` at `b0` (the positions' count), `b1` (the prologue), RSP at the entry's offset `24`;
  region 1 the `Rows` (RDI);
- `retS24` at `b5` (no positions: return `None` before the prologue);
- `regS`, registers only, RSP at offset `0`;
- `scanS` at `b2`: position `R8` (`scanAddr`) against RSI;
- `rowsS` at `b6` (the width), `b8` (the leaf's end), `b24` (the bytes' address);
- `copyS` at `b30`: the output's word at `RDI + R14` (`dstA`) and the leaf's word at
  `RBX + R14 - 8` (`srcA`);
- `nextS` at `b27`: the leaf's word at `RBX + R14` (`nextA`);
- `storeS` at `b28`: the output's word at `RDI + R14 + 8` (`dstB`);
- `tailS` at `b42`: the leaf's last word (`tailA`); `lastS` at `b44`: the output's last word.

The blocks that zero the output (`b9` to `b23`, `b33` to `b37`, `b43`) never run: the leaf lies
within the proof's bytes.
-/

namespace NativeRustcVmX64.Sumcheck.RowsLeaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RowsLeaf
open NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(16, .r15), (8, .r14), (0, .rbx)]

def entryS : SState := init [32, 40] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)]
def retS24 : SState := init [32] [(.rsp, .ptr 0 24)]
def regS : SState := init [32] [(.rsp, .ptr 0 0)]

/-- Position `R8`'s address. -/
def scanAddr : Sym := .bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r8) (.lit 8))
def scanS : SState := init [32, 8] [(.rsp, .ptr 0 0)] (aliases := [(scanAddr, (1, 0))])
def rowsS : SState := init [32, 40] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

def srcA : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .r14)) (.lit 18446744073709551608)
def dstA : Sym := .bin .add .W64 (.reg .rdi) (.reg .r14)
def copyS : SState :=
  init [32, 8, 8] [(.rsp, .ptr 0 0)] (aliases := [(dstA, (1, 0)), (srcA, (2, 0))])

def nextA : Sym := .bin .add .W64 (.reg .rbx) (.reg .r14)
def nextS : SState := init [32, 8] [(.rsp, .ptr 0 0)] (aliases := [(nextA, (1, 0))])

def dstB : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rdi) (.reg .r14)) (.lit 8)
def storeS : SState := init [32, 8] [(.rsp, .ptr 0 0)] (aliases := [(dstB, (1, 0))])

/-- The leaf's last word, `R9 + (RDX - RSI) + R11`. -/
def tailA : Sym := .bin .add .W64 (.bin .add .W64 (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) (.reg .r9))
  (.reg .r11)
def tailS : SState := init [32, 8] [(.rsp, .ptr 0 0)] (aliases := [(tailA, (1, 0))])
def lastS : SState := init [32, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

/-- What a block keeps: the frame, and the registers outside `rs`. -/
def RegsOk (S S' : SState) (rs : List Reg64) : Prop :=
  MidOk 24 0 slots S' = true ∧ S'.mem = [] ∧
    ∀ r ∈ allRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List Reg64) : Decidable (RegsOk S S' rs) := by
  unfold RegsOk; infer_instance

/-- A block writing only region 1 in `[lo, hi)`, the frame kept. -/
def WritesOk (S S' : SState) (rs : List Reg64) (lo hi : Nat) : Prop :=
  MidOk 24 0 slots S' = true ∧ (∀ w ∈ S'.mem, w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) ∧
    ∀ r ∈ allRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List Reg64) (lo hi : Nat) : Decidable (WritesOk S S' rs lo hi) := by
  unfold WritesOk; infer_instance

/-- `R8 · (RCX · 8)`, the bytes of the leaves after the queried one. -/
def kr : Sym := .bin .mul .W64 (.reg .r8) (.bin .mul .W64 (.reg .rcx) (.lit 8))

/-- `L < k · 8 width`, the borrow of the leaf's end. -/
def borrow8 : SBool := .cmp .ult .W64 (.load 1 8 8) kr

/-- The flag byte `b8` tests: the borrow or the product's overflow. -/
def flag8 : Sym :=
  .bin .merge .W8 (.bin .merge .W8 kr (.ite borrow8 (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 kr (.ite borrow8 (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .r8)
        (.ite (.cmp .mulC .W64 (.reg .r8) (.bin .mul .W64 (.reg .rcx) (.lit 8))) (.lit 1)
          (.lit 0))))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 scanS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 retS24
sym_block run_b6 := exec b6 rowsS
sym_block run_b7 := exec b7 regS
sym_block run_b8 := exec b8 rowsS
sym_block run_b15 := exec b15 regS
sym_block run_b16 := exec b16 regS
sym_block run_b24 := exec b24 rowsS
sym_block run_b25 := exec b25 regS
sym_block run_b27 := exec b27 nextS
sym_block run_b28 := exec b28 storeS
sym_block run_b29 := exec b29 regS
sym_block run_b30 := exec b30 copyS
sym_block run_b38 := exec b38 regS
sym_block run_b39 := exec b39 regS
sym_block run_b40 := exec b40 regS
sym_block run_b41 := exec b41 regS
sym_block run_b42 := exec b42 tailS
sym_block run_b44 := exec b44 lastS
sym_block run_b45 := exec b45 regS

/-! ## Exits and effects -/

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0)) label_1) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : keeps entryS (after b0 entryS) = true ∧ (after b0 entryS).mem = [] ∧
    (after b0 entryS).reg .rcx = some (.load 1 24 8) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → (after b0 entryS).reg r = entryS.reg r := by
  decide +kernel

public theorem exit_b5 : exec b5 retS24 = some (after b5 retS24, .ret (.load 0 24 8)) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : EpiOk 24 [] (after b5 retS24) = true ∧ (after b5 retS24).mem = [] ∧
    (after b5 retS24).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem exit_b1 : exec b1 entryS = some (after b1 entryS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : ProOk 24 0 slots (after b1 entryS) = true ∧
    (∀ w ∈ (after b1 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (after b1 entryS).reg .rax = some (.lit 0) ∧
    (after b1 entryS).reg .rcx = some (.bin .shl .W64 (.reg .rcx) (.lit 3)) ∧
    (after b1 entryS).reg .r8 = some (.lit 0) ∧
    (after b1 entryS).reg .r9 = some (.load 1 16 8) ∧
    (after b1 entryS).reg .r11 = some (.lit 18446744073709551608) ∧
    (after b1 entryS).reg .rdi = some (.ptr 1 0) ∧
    (after b1 entryS).reg .rsi = some (.reg .rsi) ∧
    (after b1 entryS).reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem exit_b2 : exec b2 scanS = some (after b2 scanS, .cond
    (.cmp .eq .W64 (.load 1 0 8) (.reg .rsi)) label_7) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 24 0 slots (after b2 scanS) = true ∧ (after b2 scanS).mem = [] ∧
    ∀ r ∈ allRegs, (after b2 scanS).reg r = scanS.reg r := by
  decide +kernel

public theorem exit_b3 : exec b3 regS = some (after b3 regS, .cond
    (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608)
      (.bin .add .W64 (.reg .rcx) (.reg .r11))) (.lit 18446744073709551608))) label_4) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : RegsOk regS (after b3 regS) [.r8, .r10, .r11] ∧
    (after b3 regS).reg .r8 = some (.bin .add .W64 (.reg .r8) (.lit 1)) ∧
    (after b3 regS).reg .r11 =
      some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r11)) := by
  decide +kernel

public theorem exit_b4 : exec b4 regS = some (after b4 regS, .jump label_40) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : RegsOk regS (after b4 regS) [] := by decide +kernel

public theorem exit_b6 : exec b6 rowsS = some (after b6 rowsS, .cond
    (.and (.not (.cmp .ult .W64 (.load 1 32 8) (.lit 64)))
      (.not (.cmp .eq .W64 (.load 1 32 8) (.lit 64)))) label_8) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : MidOk 24 0 slots (after b6 rowsS) = true ∧ (after b6 rowsS).mem = [] ∧
    (after b6 rowsS).reg .rcx = some (.load 1 32 8) ∧
    ∀ r ∈ allRegs, [Reg64.rcx].contains r = false → (after b6 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b7 : exec b7 regS = some (after b7 regS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)) label_10) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : RegsOk regS (after b7 regS) [.rax] ∧
    (after b7 regS).reg .rax = some (.lit 1) := by
  decide +kernel

public theorem exit_b15 : exec b15 regS = some (after b15 regS, .jump label_40) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : RegsOk regS (after b15 regS) [.rcx] ∧
    (after b15 regS).reg .rcx = some (.lit 0) := by
  decide +kernel

public theorem exit_b8 : exec b8 rowsS = some (after b8 rowsS, .cond
    (.not (.cmp .eq .W8 flag8 (.lit 1))) label_18) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
public theorem ok_b8 : MidOk 24 0 slots (after b8 rowsS) = true ∧ (after b8 rowsS).mem = [] ∧
    (after b8 rowsS).reg .rbx = some (.reg .rdx) ∧
    (after b8 rowsS).reg .rsi = some (.bin .mul .W64 (.reg .rcx) (.lit 8)) ∧
    (after b8 rowsS).reg .r14 = some (.load 1 8 8) ∧
    (after b8 rowsS).reg .rdx = some (.bin .sub .W64 (.load 1 8 8) kr) ∧
    ∀ r ∈ allRegs, [Reg64.rax, .rbx, .rdx, .rsi, .r8, .r9, .r14].contains r = false →
      (after b8 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b16 : exec b16 regS = some (after b16 regS, .cond
    (.not (.cmp .ult .W64 (.reg .rdx) (.reg .rsi))) label_19) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : RegsOk regS (after b16 regS) [.r8, .r10] ∧
    (after b16 regS).reg .r8 = some (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551608)) ∧
    (after b16 regS).reg .r10 = some (.bin .add .W64 (.bin .shr .W64
      (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551608)) (.lit 3)) (.lit 1)) := by
  decide +kernel

public theorem exit_b24 : exec b24 rowsS = some (after b24 rowsS, .cond
    (.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)) label_20) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem ok_b24 : MidOk 24 0 slots (after b24 rowsS) = true ∧ (after b24 rowsS).mem = [] ∧
    (after b24 rowsS).reg .rax = some (.lit 1) ∧ (after b24 rowsS).reg .rdi = some (.reg .rbx) ∧
    (after b24 rowsS).reg .r9 = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, [Reg64.rax, .rdi, .r9].contains r = false →
      (after b24 rowsS).reg r = rowsS.reg r := by
  decide +kernel

public theorem exit_b25 : exec b25 regS = some (after b25 regS, .jump label_27) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem ok_b25 : RegsOk regS (after b25 regS) [.rbx, .r10, .r11, .r14, .r15] ∧
    (after b25 regS).reg .rbx = some (.bin .add .W64 (.lit 8) (.bin .add .W64
      (.bin .mul .W64 (.reg .r11) (.reg .rcx)) (.bin .add .W64 (.reg .r9) (.reg .r14)))) ∧
    (after b25 regS).reg .r10 =
      some (.bin .and .W64 (.reg .r10) (.lit 18446744073709551614)) ∧
    (after b25 regS).reg .r11 = some (.lit 0) ∧
    (after b25 regS).reg .r15 = some (.lit 0) := by
  decide +kernel

public theorem exit_b29 : exec b29 regS = some (after b29 regS, .cond
    (.or (.cmp .ult .W64 (.reg .rsi) (.reg .r15)) (.cmp .eq .W64 (.reg .rsi) (.reg .r15)))
    label_28) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : RegsOk regS (after b29 regS) [.r14] ∧
    (after b29 regS).reg .r14 = some (.reg .r15) := by
  decide +kernel

public theorem exit_b30 : exec b30 copyS = some (after b30 copyS, .cond
    (.and (.not (.cmp .ult .W64 (.reg .rsi) (.bin .add .W64 (.reg .r14) (.lit 8))))
      (.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.reg .r14) (.lit 8))))) label_32) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem ok_b30 : WritesOk copyS (after b30 copyS) [.r15] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b30 copyS).mem = some (.load 2 0 8, t)) ∧
    (after b30 copyS).reg .r15 = some (.bin .add .W64 (.reg .r14) (.lit 8)) := by
  decide +kernel

public theorem exit_b27 : exec b27 nextS = some (after b27 nextS, .fall) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : MidOk 24 0 slots (after b27 nextS) = true ∧ (after b27 nextS).mem = [] ∧
    (after b27 nextS).reg .r15 = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, [Reg64.r15].contains r = false → (after b27 nextS).reg r = nextS.reg r := by
  decide +kernel

public theorem exit_b28 : exec b28 storeS = some (after b28 storeS, .cond
    (.cmp .eq .W64 (.reg .r10) (.bin .add .W64 (.lit 2) (.reg .r11))) label_34) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : WritesOk storeS (after b28 storeS) [.r11, .r15] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b28 storeS).mem = some (.reg .r15, t)) ∧
    (after b28 storeS).reg .r11 = some (.bin .add .W64 (.lit 2) (.reg .r11)) ∧
    (after b28 storeS).reg .r15 = some (.bin .add .W64 (.reg .r14) (.lit 16)) := by
  decide +kernel

public theorem exit_b38 : exec b38 regS = some (after b38 regS, .cond
    (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r8) (.lit 8)) (.lit 0))) label_40) :=
  run_b38.trans (by rw [after_eq run_b38])
public theorem ok_b38 : RegsOk regS (after b38 regS) [] := by decide +kernel

public theorem exit_b39 : exec b39 regS = some (after b39 regS, .jump label_36) :=
  run_b39.trans (by rw [after_eq run_b39])
public theorem ok_b39 : RegsOk regS (after b39 regS) [.rdi] ∧
    (after b39 regS).reg .rdi =
      some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r14) (.reg .rdi))) := by
  decide +kernel

public theorem exit_b40 : exec b40 regS = some (after b40 regS, .fall) :=
  run_b40.trans (by rw [after_eq run_b40])
public theorem ok_b40 : RegsOk regS (after b40 regS) [.r11] ∧
    (after b40 regS).reg .r11 = some (.lit 0) := by
  decide +kernel

public theorem exit_b41 : exec b41 regS = some (after b41 regS, .cond
    (.or (.cmp .ult .W64 (.reg .rsi) (.bin .shl .W64 (.reg .r11) (.lit 3)))
      (.cmp .eq .W64 (.reg .rsi) (.bin .shl .W64 (.reg .r11) (.lit 3)))) label_37) :=
  run_b41.trans (by rw [after_eq run_b41])
public theorem ok_b41 : RegsOk regS (after b41 regS) [.r11] ∧
    (after b41 regS).reg .r11 = some (.bin .shl .W64 (.reg .r11) (.lit 3)) := by
  decide +kernel

public theorem exit_b42 : exec b42 tailS = some (after b42 tailS, .jump label_39) :=
  run_b42.trans (by rw [after_eq run_b42])
public theorem ok_b42 : MidOk 24 0 slots (after b42 tailS) = true ∧ (after b42 tailS).mem = [] ∧
    (after b42 tailS).reg .rdx = some (.load 1 0 8) ∧
    ∀ r ∈ allRegs, [Reg64.rdx, .r9].contains r = false →
      (after b42 tailS).reg r = tailS.reg r := by
  decide +kernel

public theorem exit_b44 : exec b44 lastS = some (after b44 lastS, .fall) :=
  run_b44.trans (by rw [after_eq run_b44])
public theorem ok_b44 : WritesOk lastS (after b44 lastS) [] 0 8 ∧
    (∀ t < 8, findWrite 1 t (after b44 lastS).mem = some (.reg .rdx, t)) := by
  decide +kernel

public theorem exit_b45 : exec b45 regS = some (after b45 regS, .ret (.load 0 24 8)) :=
  run_b45.trans (by rw [after_eq run_b45])
public theorem ok_b45 : EpiOk 24 slots (after b45 regS) = true ∧ (after b45 regS).mem = [] ∧
    (after b45 regS).reg .rdx = some (.reg .rcx) ∧ (after b45 regS).reg .rax = some (.reg .rax) := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.RowsLeaf
