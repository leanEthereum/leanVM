module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Layout.Stack.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Ladder
public import Bridge.NativeRustcVmX64.Code.Vm.Ladder.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Ladder
public meta import NativeRustcVmX64.Layout.Stack.Common

/-!
# `ladder`'s blocks, run by the symbolic executor (x86-64)

`ladder` is a leaf: `b0` pushes RBP, R15 to R12, RBX (at `88` to `48` of the 96-byte frame) and
checks the window (else `b9`, `b20` store the `None` tag); `b1`, `b4`, `b10`, `b14` compare `μ`
with `20`, `24`, `28`, `32`, and `b2`, `b3`, `b5`, `b11`, `b15`, `b21` pick the level count `n`
(`3` to `7`, in R8) and the registers of the levels past the third (level `6`'s rate in the frame's
word `0`); `b6` compares `n` with `QUERY_LEVELS`' entry; `b7`, `b12`, `b16`, `b22`, `b23` load the
query counts from `QUERY_TABLE`'s entry; `b8`, `b13`, `b17`, `b18` zero the missing ones; `b19`
stores the result, `b20` its tag and returns.

Three environments, each from the machine state its first block starts in:
- `outS` (at the entry, outside the window): region 0 the frame, region 1 the result (RDI);
- `entryA` (at the entry, inside): region 0 the frame, region 1 `QUERY_LEVELS`' entry word (the
  address `b6` computes, `lvSym`), up to `b7` (`H3` to `H7`, by the count);
- `midS` (at `b7`): region 0 the frame (RSP at its base), region 1 the result (RDI), region 2
  `QUERY_TABLE`'s entry row (`qtSym`, as `b7` computes it), to the return.
-/

namespace NativeRustcVmX64.Layout.Ladder

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Ladder NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.Stack (WritesW)

@[expose] public section


/-- The frame's slots. -/
def slots : Slots := [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

/-- `x + c`. -/
abbrev addS (r : Reg64) (c : Nat) : Sym := .bin .add .W64 (.reg r) (.lit c)

/-- `r - 1`, as `b0` computes it. -/
def rm1 : Sym := addS .rdx 18446744073709551615

/-- `QUERY_LEVELS`' entry `(r - 1, μ - 16)`, as `b6` computes it (`136 (r - 1)` as
`(r - 1) · 2^7 + (r - 1) · 8`). -/
def lvSym : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .add .W64
    (.bin .add .W64 (.bin .shl .W64 rm1 (.lit 7)) (.bin .mul .W64 rm1 (.lit 8)))
    (.label (NativeRustcVmX64.itemLabel .queryLevels))) (.bin .mul .W64 (.reg .rsi) (.lit 8))) (.lit 18446744073709551488)

/-- `QUERY_TABLE`'s entry row `(r - 1, μ - 16)`, as `b7` computes it from R13 = `r - 1` and
R12 = `μ - 16`. -/
def qtSym : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 952))
    (.label (NativeRustcVmX64.itemLabel .queryTable))) (.bin .mul .W64 (.reg .r12) (.lit 56))

/-- `b0`'s window test: outside. -/
def winSym : SBool :=
  .cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.reg .rax)
      (.ite (.cmp .ult .W64 (addS .rsi 18446744073709551600) (.lit 17)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rcx)
      (.ite (.cmp .ult .W64 (addS .rdx 18446744073709551615) (.lit 4)) (.lit 1) (.lit 0))))
    (.lit 0)

/-- `b1`, `b4`, `b10`, `b14`'s test: `μ ≥ c`, signed. -/
def geSym (c : Nat) : SBool :=
  (SBool.msb .W64 (.bin .sub .W64 (.reg .rsi) (.lit c))).beq (.cmp .subV .W64 (.reg .rsi) (.lit c))

/-- `b6`'s test: the count is not `QUERY_LEVELS`' entry. -/
def cntSym (n : Nat) : SBool := (SBool.cmp .eq .W64 (.load 1 0 8) (.lit n)).not

/-- `b7`, `b12`, `b16`, `b22`'s tests on `n - 1`. -/
def nm1 : Sym := addS .r8 18446744073709551615

def outS : SState := init [104, 184] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]
def entryA : SState := init [104, 8] [(.rsp, .ptr 0 96)] [] [] [(lvSym, (1, 0))]
def midS : SState := init [104, 184, 56] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] [(qtSym, (2, 0))]

def O0 : SState := after b0 outS
def O9 : SState := after b9 O0
def A0 : SState := after b0 entryA
def A1 : SState := after b1 A0
def A2 : SState := after b2 A1
def A3a : SState := after b3 A2
def A4 : SState := after b4 A1
def A5 : SState := after b5 A4
def A10 : SState := after b10 A4
def A11 : SState := after b11 A10
def A3b : SState := after b3 A11
def A14 : SState := after b14 A10
def A15 : SState := after b15 A14
def A21 : SState := after b21 A14
def H3 : SState := after b6 A3a
def H4 : SState := after b6 A5
def H5 : SState := after b6 A3b
def H6 : SState := after b6 A15
def H7 : SState := after b6 A21
def B7 : SState := after b7 midS
def B8 : SState := after b8 B7
def B12 : SState := after b12 B7
def B13 : SState := after b13 B12
def B16 : SState := after b16 B12
def B22 : SState := after b22 B16
def B23 : SState := after b23 B22
def C17a : SState := after b17 B8
def C17b : SState := after b17 B13
def C17c : SState := after b17 B16
def C18a : SState := after b18 C17a
def C18b : SState := after b18 C17b
def C18c : SState := after b18 C17c
def C18d : SState := after b18 B22
def C19a : SState := after b19 C18a
def C19b : SState := after b19 C18b
def C19c : SState := after b19 C18c
def C19d : SState := after b19 C18d
def C19e : SState := after b19 B23

/-- The result's words every path stores, but the query counts of levels `3` to `6`. -/
def common : List (Nat × Sym) :=
  [(0, .lit 1), (8, .lit 6), (16, .reg .rdx), (24, .load 2 0 8), (32, .lit 4), (40, addS .rdx 3),
    (48, .load 2 8 8), (56, .lit 4), (64, addS .rdx 6), (72, .load 2 16 8), (80, .reg .r15),
    (88, .reg .r10), (104, .reg .r11), (112, .reg .r9), (128, .reg .r14), (136, .reg .rbx),
    (152, .reg .rbp), (160, .load 0 0 8), (176, .reg .r8)]

/-- A path's end: the registers restored, the result's words, the writes in the frame's scratch
and the result. -/
def EndOk (S : SState) (v3 v4 v5 v6 : Sym) : Prop :=
  EpiOk 96 slots S = true ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 48) ∨ (w.r = 1 ∧ w.off + w.n ≤ 184)) ∧
    WritesW 1 (common ++ [(96, v3), (120, v4), (144, v5), (168, v6)]) S = true

instance (S : SState) (v3 v4 v5 v6 : Sym) : Decidable (EndOk S v3 v4 v5 v6) := by
  unfold EndOk; infer_instance

/-- At `b7` by a head path: the prologue done, the registers of the count `n`, level `6`'s rate
in the frame's word `0`. -/
def HeadOk (S : SState) (n : Nat) : Prop :=
  ProOk 96 0 slots S = true ∧ (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    S.reg .rdi = some (.reg .rdi) ∧ S.reg .rdx = some (.reg .rdx) ∧
    S.reg .r8 = some (.lit n) ∧ S.reg .r12 = some (addS .rsi 18446744073709551600) ∧
    S.reg .r13 = some rm1 ∧
    (3 < n → S.reg .r15 = some (.lit 4) ∧ S.reg .r10 = some (addS .rdx 9)) ∧
    (4 < n → S.reg .r11 = some (.lit 4) ∧ S.reg .r9 = some (addS .rdx 12)) ∧
    (5 < n → S.reg .r14 = some (.lit 4) ∧ S.reg .rbx = some (addS .rdx 15)) ∧
    (6 < n → S.reg .rbp = some (.lit 4) ∧ WritesW 0 [(0, addS .rdx 18)] S = true)

instance (S : SState) (n : Nat) : Decidable (HeadOk S n) := by unfold HeadOk; infer_instance

end

set_option Elab.async false

sym_block run_o0 := exec b0 outS
sym_block run_o9 := exec b9 O0
sym_block run_o20 := exec b20 O9
sym_block run_a0 := exec b0 entryA
sym_block run_a1 := exec b1 A0
sym_block run_a2 := exec b2 A1
sym_block run_a3a := exec b3 A2
sym_block run_a4 := exec b4 A1
sym_block run_a5 := exec b5 A4
sym_block run_a10 := exec b10 A4
sym_block run_a11 := exec b11 A10
sym_block run_a3b := exec b3 A11
sym_block run_a14 := exec b14 A10
sym_block run_a15 := exec b15 A14
sym_block run_a21 := exec b21 A14
sym_block run_h3 := exec b6 A3a
sym_block run_h4 := exec b6 A5
sym_block run_h5 := exec b6 A3b
sym_block run_h6 := exec b6 A15
sym_block run_h7 := exec b6 A21
sym_block run_b7 := exec b7 midS
sym_block run_b8 := exec b8 B7
sym_block run_b12 := exec b12 B7
sym_block run_b13 := exec b13 B12
sym_block run_b16 := exec b16 B12
sym_block run_b22 := exec b22 B16
sym_block run_b23 := exec b23 B22
sym_block run_b17a := exec b17 B8
sym_block run_b17b := exec b17 B13
sym_block run_b17c := exec b17 B16
sym_block run_b18a := exec b18 C17a
sym_block run_b18b := exec b18 C17b
sym_block run_b18c := exec b18 C17c
sym_block run_b18d := exec b18 B22
sym_block run_b19a := exec b19 C18a
sym_block run_b19b := exec b19 C18b
sym_block run_b19c := exec b19 C18c
sym_block run_b19d := exec b19 C18d
sym_block run_b19e := exec b19 B23
sym_block run_b20a := exec b20 C19a
sym_block run_b20b := exec b20 C19b
sym_block run_b20c := exec b20 C19c
sym_block run_b20d := exec b20 C19d
sym_block run_b20e := exec b20 C19e

public theorem exit_o0 : exec b0 outS = some (O0, .cond winSym NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_o0.trans (by rw [show O0 = _ from after_eq run_o0]; rfl)
public theorem exit_o9 : exec b9 O0 = some (O9, .jump NativeRustcVmX64.Vm.Ladder.label_20) :=
  run_o9.trans (by rw [show O9 = _ from after_eq run_o9])
public theorem exit_o20 : exec b20 O9 = some (after b20 O9, .ret (.load 0 96 8)) :=
  run_o20.trans (by rw [after_eq run_o20])
public theorem end_o20 : keeps outS (after b20 O9) = true ∧
    (after b20 O9).reg .rsp = some (.ptr 0 104) ∧
    (∀ w ∈ (after b20 O9).mem, (w.r = 0 ∧ w.off + w.n ≤ 96) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8)) ∧
    WritesW 1 [(0, .lit 0)] (after b20 O9) = true := by
  decide +kernel

public theorem exit_a0 : exec b0 entryA = some (A0, .cond winSym NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_a0.trans (by rw [show A0 = _ from after_eq run_a0]; rfl)
public theorem exit_a1 : exec b1 A0 = some (A1, .cond (geSym 20) NativeRustcVmX64.Vm.Ladder.label_4) :=
  run_a1.trans (by rw [show A1 = _ from after_eq run_a1]; rfl)
public theorem exit_a2 : exec b2 A1 = some (A2, .fall) :=
  run_a2.trans (by rw [show A2 = _ from after_eq run_a2])
public theorem exit_a3a : exec b3 A2 = some (A3a, .jump NativeRustcVmX64.Vm.Ladder.label_6) :=
  run_a3a.trans (by rw [show A3a = _ from after_eq run_a3a])
public theorem exit_a4 : exec b4 A1 = some (A4, .cond (geSym 24) NativeRustcVmX64.Vm.Ladder.label_10) :=
  run_a4.trans (by rw [show A4 = _ from after_eq run_a4]; rfl)
public theorem exit_a5 : exec b5 A4 = some (A5, .fall) :=
  run_a5.trans (by rw [show A5 = _ from after_eq run_a5])
public theorem exit_a10 : exec b10 A4 = some (A10, .cond (geSym 28) NativeRustcVmX64.Vm.Ladder.label_14) :=
  run_a10.trans (by rw [show A10 = _ from after_eq run_a10]; rfl)
public theorem exit_a11 : exec b11 A10 = some (A11, .jump NativeRustcVmX64.Vm.Ladder.label_3) :=
  run_a11.trans (by rw [show A11 = _ from after_eq run_a11])
public theorem exit_a3b : exec b3 A11 = some (A3b, .jump NativeRustcVmX64.Vm.Ladder.label_6) :=
  run_a3b.trans (by rw [show A3b = _ from after_eq run_a3b])
public theorem exit_a14 : exec b14 A10 = some (A14, .cond (geSym 32) NativeRustcVmX64.Vm.Ladder.label_21) :=
  run_a14.trans (by rw [show A14 = _ from after_eq run_a14]; rfl)
public theorem exit_a15 : exec b15 A14 = some (A15, .jump NativeRustcVmX64.Vm.Ladder.label_6) :=
  run_a15.trans (by rw [show A15 = _ from after_eq run_a15])
public theorem exit_a21 : exec b21 A14 = some (A21, .jump NativeRustcVmX64.Vm.Ladder.label_6) :=
  run_a21.trans (by rw [show A21 = _ from after_eq run_a21])
public theorem exit_h3 : exec b6 A3a = some (H3, .cond (cntSym 3) NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_h3.trans (by rw [show H3 = _ from after_eq run_h3]; rfl)
public theorem exit_h4 : exec b6 A5 = some (H4, .cond (cntSym 4) NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_h4.trans (by rw [show H4 = _ from after_eq run_h4]; rfl)
public theorem exit_h5 : exec b6 A3b = some (H5, .cond (cntSym 5) NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_h5.trans (by rw [show H5 = _ from after_eq run_h5]; rfl)
public theorem exit_h6 : exec b6 A15 = some (H6, .cond (cntSym 6) NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_h6.trans (by rw [show H6 = _ from after_eq run_h6]; rfl)
public theorem exit_h7 : exec b6 A21 = some (H7, .cond (cntSym 7) NativeRustcVmX64.Vm.Ladder.label_9) :=
  run_h7.trans (by rw [show H7 = _ from after_eq run_h7]; rfl)
public theorem ok_h3 : HeadOk H3 3 := by decide +kernel
public theorem ok_h4 : HeadOk H4 4 := by decide +kernel
public theorem ok_h5 : HeadOk H5 5 := by decide +kernel
public theorem ok_h6 : HeadOk H6 6 := by decide +kernel
public theorem ok_h7 : HeadOk H7 7 := by decide +kernel

public theorem exit_b7 : exec b7 midS = some (B7,
    .cond (SBool.cmp .eq .W64 nm1 (.lit 2)).not NativeRustcVmX64.Vm.Ladder.label_12) :=
  run_b7.trans (by rw [show B7 = _ from after_eq run_b7]; rfl)
public theorem exit_b8 : exec b8 B7 = some (B8, .jump NativeRustcVmX64.Vm.Ladder.label_17) :=
  run_b8.trans (by rw [show B8 = _ from after_eq run_b8])
public theorem exit_b12 : exec b12 B7 = some (B12,
    .cond (SBool.cmp .eq .W32 nm1 (.lit 3)).not NativeRustcVmX64.Vm.Ladder.label_16) :=
  run_b12.trans (by rw [show B12 = _ from after_eq run_b12]; rfl)
public theorem exit_b13 : exec b13 B12 = some (B13, .jump NativeRustcVmX64.Vm.Ladder.label_17) :=
  run_b13.trans (by rw [show B13 = _ from after_eq run_b13])
public theorem exit_b16 : exec b16 B12 = some (B16,
    .cond (SBool.cmp .eq .W32 nm1 (.lit 4)).not NativeRustcVmX64.Vm.Ladder.label_22) :=
  run_b16.trans (by rw [show B16 = _ from after_eq run_b16]; rfl)
public theorem exit_b22 : exec b22 B16 = some (B22,
    .cond (SBool.cmp .eq .W32 nm1 (.lit 5)) NativeRustcVmX64.Vm.Ladder.label_18) :=
  run_b22.trans (by rw [show B22 = _ from after_eq run_b22]; rfl)
public theorem exit_b23 : exec b23 B22 = some (B23, .jump NativeRustcVmX64.Vm.Ladder.label_19) :=
  run_b23.trans (by rw [show B23 = _ from after_eq run_b23])
public theorem exit_b17a : exec b17 B8 = some (C17a, .fall) :=
  run_b17a.trans (by rw [show C17a = _ from after_eq run_b17a])
public theorem exit_b17b : exec b17 B13 = some (C17b, .fall) :=
  run_b17b.trans (by rw [show C17b = _ from after_eq run_b17b])
public theorem exit_b17c : exec b17 B16 = some (C17c, .fall) :=
  run_b17c.trans (by rw [show C17c = _ from after_eq run_b17c])
public theorem exit_b18a : exec b18 C17a = some (C18a, .fall) :=
  run_b18a.trans (by rw [show C18a = _ from after_eq run_b18a])
public theorem exit_b18b : exec b18 C17b = some (C18b, .fall) :=
  run_b18b.trans (by rw [show C18b = _ from after_eq run_b18b])
public theorem exit_b18c : exec b18 C17c = some (C18c, .fall) :=
  run_b18c.trans (by rw [show C18c = _ from after_eq run_b18c])
public theorem exit_b18d : exec b18 B22 = some (C18d, .fall) :=
  run_b18d.trans (by rw [show C18d = _ from after_eq run_b18d])
public theorem exit_b19a : exec b19 C18a = some (C19a, .fall) :=
  run_b19a.trans (by rw [show C19a = _ from after_eq run_b19a])
public theorem exit_b19b : exec b19 C18b = some (C19b, .fall) :=
  run_b19b.trans (by rw [show C19b = _ from after_eq run_b19b])
public theorem exit_b19c : exec b19 C18c = some (C19c, .fall) :=
  run_b19c.trans (by rw [show C19c = _ from after_eq run_b19c])
public theorem exit_b19d : exec b19 C18d = some (C19d, .fall) :=
  run_b19d.trans (by rw [show C19d = _ from after_eq run_b19d])
public theorem exit_b19e : exec b19 B23 = some (C19e, .fall) :=
  run_b19e.trans (by rw [show C19e = _ from after_eq run_b19e])
public theorem exit_b20a : exec b20 C19a = some (after b20 C19a, .ret (.load 0 96 8)) :=
  run_b20a.trans (by rw [after_eq run_b20a])
public theorem exit_b20b : exec b20 C19b = some (after b20 C19b, .ret (.load 0 96 8)) :=
  run_b20b.trans (by rw [after_eq run_b20b])
public theorem exit_b20c : exec b20 C19c = some (after b20 C19c, .ret (.load 0 96 8)) :=
  run_b20c.trans (by rw [after_eq run_b20c])
public theorem exit_b20d : exec b20 C19d = some (after b20 C19d, .ret (.load 0 96 8)) :=
  run_b20d.trans (by rw [after_eq run_b20d])
public theorem exit_b20e : exec b20 C19e = some (after b20 C19e, .ret (.load 0 96 8)) :=
  run_b20e.trans (by rw [after_eq run_b20e])
public theorem end_a : EndOk (after b20 C19a) (.lit 0) (.lit 0) (.lit 0) (.lit 0) := by
  decide +kernel
public theorem end_b : EndOk (after b20 C19b) (.load 2 24 8) (.lit 0) (.lit 0) (.lit 0) := by
  decide +kernel
public theorem end_c : EndOk (after b20 C19c) (.load 2 24 8) (.load 2 32 8) (.lit 0) (.lit 0) := by
  decide +kernel
public theorem end_d : EndOk (after b20 C19d) (.load 2 24 8) (.load 2 32 8) (.load 2 40 8)
    (.lit 0) := by
  decide +kernel
public theorem end_e : EndOk (after b20 C19e) (.load 2 24 8) (.load 2 32 8) (.load 2 40 8)
    (.load 2 48 8) := by
  decide +kernel

end NativeRustcVmX64.Layout.Ladder
