module

public import NativeRustcVmX64.Layout.Common
public import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddTerm
public meta import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddTerm
public meta import NativeRustcVmX64.Layout.Common

/-!
# `FormBuf::add_term`'s blocks, run by the symbolic executor (x86-64)

Region 0 of every environment is the frame: the five pushes (`58` bytes, RSP at offset `0` in
the body) and the return address above. Then:
- `entryS` (`b0`, `b10`, `b1`): the count (region 1, RDI), the term `t` (region 2, RSI);
- `regsS` (`b2`, `b4`, `b6`, `b7`, `b9`, `b12`, `b13`, `b15`, `b16`): the frame alone;
- `degS` (`b5`): term `j` (region 1, R10);
- `colS` (`b8`): term `j`'s columns (region 1, R15 at offset `2`), `t`'s (region 2, R11 at
  offset `2`), the index R12 below `2`;
- `foundS` (`b11`): term `j` (region 1, R10);
- `pushS` (`b14`): the new term (region 1, R8), `t` (region 2, RSI), the count (region 3, RDI).
-/

namespace NativeRustcVmX64.Layout.FormBufAddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FormBufAddTerm
open NativeRustcVmX64.Transcript (after after_eq exec_after EpiOk MidOk ProOk)
open NativeRustcVm.Layout (formCap)

@[expose] public section

/-- At the entry: the frame, RSP at offset `58`; the count (RDI); `t` (RSI). -/
def entryS : SState := init [66, 8, 32] [(.rsp, .ptr 0 58), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]
/-- The body without memory but the frame, RSP at offset `0`. -/
def regsS : SState := init [66] [(.rsp, .ptr 0 0)]
/-- At `.L5`: term `j` (R10). -/
def degS : SState := init [66, 32] [(.rsp, .ptr 0 0), (.r9, .ptr 1 0)]
/-- At `b8`: the two terms' column pointers and the bounded comparison index. -/
def colS : SState :=
  init [66, 32, 32] [(.rsp, .ptr 0 0), (.r14, .ptr 1 2), (.r10, .ptr 2 2)] [] [(.reg .r15, 2)]
/-- At `.L13`: term `j` (R10). -/
def foundS : SState := init [66, 32, 24] [(.rsp, .ptr 0 0), (.r9, .ptr 1 0), (.rdx, .ptr 2 0)]
/-- The source term and coefficient can overlap, so load the columns before introducing the
coefficient's region. -/
def b14a : List Directive := b14.take 2
def b14b : List Directive := b14.drop 2
def colsS : SState := init [66, 32] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0)]
def pushS : SState :=
  init [66, 32, 24, 8] [(.rsp, .ptr 0 0), (.rcx, .ptr 1 0), (.rdx, .ptr 2 0), (.rdi, .ptr 3 0)]

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) := [(50, .rbp), (42, .r15), (34, .r14), (26, .rbx)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b10 := exec b10 (after b0 entryS)
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 regsS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 degS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 colS
sym_block run_b9 := exec b9 regsS
sym_block run_b11 := exec b11 foundS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS
sym_block run_b14a := exec b14a colsS
sym_block run_b14b := exec b14b pushS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 regsS

/-- The count. -/
@[expose] public def nS : Sym := .load 1 0 8

/-- The count's address plus `8 + 32 n`, the end of the terms. -/
@[expose] public def endS : Sym :=
  .bin .add .W64 (.lit 8) (.bin .add .W64 (.ptr 1 0) (.bin .shl .W64 nS (.lit 5)))

/-- A body block: the frame kept, nothing written. -/
@[expose] public def Quiet (S : SState) : Prop := MidOk 58 0 slots S = true ∧ S.mem = []

public theorem b0_facts : keeps entryS (after b0 entryS) = true ∧ (after b0 entryS).mem = [] ∧
    (after b0 entryS).flags.cf = some (.cmp .ult .W64 nS (.lit lit% formCap)) ∧
    (after b0 entryS).flags.zf = some (.cmp .eq .W64 nS (.lit lit% formCap)) := by
  decide +kernel

public theorem b1_facts : ProOk 58 0 slots (after b1 (after b0 entryS)) = true ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 58) ∧
    (after b1 (after b0 entryS)).reg .rcx = some endS ∧
    (after b1 (after b0 entryS)).reg .r8 = some (.un (.zext .W16) .W32 (.load 2 0 2)) ∧
    (after b1 (after b0 entryS)).reg .rax = some nS ∧
    (after b1 (after b0 entryS)).reg .rdi = some (.ptr 1 0) ∧
    (after b1 (after b0 entryS)).reg .rsi = some (.ptr 2 0) ∧
    (after b1 (after b0 entryS)).reg .rdx = some (.reg .rdx) ∧
    (after b1 (after b0 entryS)).flags.zf =
      some (.cmp .eq .W64 (.bin .and .W64 nS nS) (.lit 0)) := by
  decide +kernel

/-- The registers the search keeps. -/
@[expose] public def keepS : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8]

public theorem b2_facts : Quiet (after b2 regsS) ∧ Arrays.keepsRegs regsS (after b2 regsS) keepS ∧
    (after b2 regsS).reg .r9 = some (.bin .add .W64 (.reg .rdi) (.lit 8)) ∧
    (after b2 regsS).reg .r10 =
      some (.ite (.not (.cmp .ult .W16 (.reg .r8) (.lit 3))) (.lit 2)
        (.bin .add .W64 (.reg .rsi) (.lit 2))) ∧
    (after b2 regsS).reg .r11 = some (.lit 2) ∧
    (after b2 regsS).reg .rbx = some (.un (.zext .W16) .W32
      (.ite (.not (.cmp .ult .W16 (.reg .r8) (.lit 3))) (.lit 0)
        (.un .trunc .W32 (.reg .r8)))) := by
  unfold Quiet; decide +kernel

/-- The registers the search loop keeps. -/
@[expose] public def keepL : List Reg64 := keepS ++ [.r10, .r11, .rbx]

public theorem b4_facts : Quiet (after b4 regsS) ∧ Arrays.keepsRegs regsS (after b4 regsS) keepL ∧
    (after b4 regsS).reg .r9 = some (.bin .add .W64 (.lit 32) (.reg .r9)) ∧
    (after b4 regsS).flags.zf = some (.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.reg .r9)) (.reg .rcx)) := by
  unfold Quiet; decide +kernel

public theorem b5_facts : Quiet (after b5 degS) ∧
    Arrays.keepsRegs degS (after b5 degS) (.r9 :: keepL) ∧
    (after b5 degS).flags.zf = some (.cmp .eq .W16 (.load 1 0 2) (.reg .r8)) := by
  unfold Quiet; decide +kernel

public theorem b6_facts : Quiet (after b6 regsS) ∧
    Arrays.keepsRegs regsS (after b6 regsS) (.r9 :: keepL) ∧
    (after b6 regsS).reg .r14 =
      some (.ite (.not (.cmp .ult .W16 (.reg .r8) (.lit 3))) (.reg .r11)
        (.bin .add .W64 (.reg .r9) (.lit 2))) ∧
    (after b6 regsS).reg .r15 = some (.lit 0) := by
  unfold Quiet; decide +kernel

public theorem b7_facts : Quiet (after b7 regsS) ∧
    Arrays.keepsRegs regsS (after b7 regsS) (.r9 :: .r15 :: .r14 :: keepL) ∧
    (after b7 regsS).flags.zf = some (.cmp .eq .W64 (.reg .rbx) (.reg .r15)) := by
  unfold Quiet; decide +kernel

public theorem b8_facts : Quiet (after b8 colS) ∧
    Arrays.keepsRegs colS (after b8 colS) (.r9 :: .r14 :: keepL) ∧
    (after b8 colS).reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧
    (after b8 colS).flags.zf = some (.cmp .eq .W16
      (.un (.zext .W16) .W32 (.loadx 1 2 (.bin .mul .W64 (.reg .r15) (.lit 2)) 2))
      (.loadx 2 2 (.bin .mul .W64 (.reg .r15) (.lit 2)) 2)) := by
  unfold Quiet; decide +kernel

public theorem b9_facts : Quiet (after b9 regsS) ∧
    Arrays.keepsRegs regsS (after b9 regsS) (.r9 :: keepL) := by
  unfold Quiet; decide +kernel

public theorem b11_facts : MidOk 58 0 slots (after b11 foundS) = true ∧
    (∀ w ∈ (after b11 foundS).mem, w.r = 1 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b11 foundS).mem =
      some (.bin .xor .W64 (.load 1 8 8) (.load 2 0 8), i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b11 foundS).mem =
      some (.bin .xor .W64 (.load 1 16 8) (.load 2 8 8), i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) (after b11 foundS).mem =
      some (.bin .xor .W64 (.load 1 24 8) (.load 2 16 8), i)) := by decide +kernel

public theorem b12_facts : Quiet (after b12 regsS) ∧
    Arrays.keepsRegs regsS (after b12 regsS) keepL ∧
    (after b12 regsS).flags.zf = some (.cmp .eq .W64 (.reg .rax) (.lit lit% formCap)) := by
  unfold Quiet; decide +kernel

public theorem b13_facts : Quiet (after b13 regsS) ∧ (after b13 regsS).reg .rax = some (.lit 0) := by
  unfold Quiet; decide +kernel

@[expose] public def keepCols : List Reg64 := [.rax, .rcx, .rdx, .rdi, .r8]
public theorem b14a_facts : Quiet (after b14a colsS) ∧
    Arrays.keepsRegs colsS (after b14a colsS) keepCols = true ∧
    (after b14a colsS).reg .rsi = some (.load 1 2 4) := by unfold Quiet; decide +kernel

public theorem b14b_facts : MidOk 58 0 slots (after b14b pushS) = true ∧
    (∀ w ∈ (after b14b pushS).mem, (w.r = 1 ∧ w.off + w.n ≤ 32) ∨ (w.r = 3 ∧ w.off + w.n ≤ 8) ∨
      (w.r = 0 ∧ w.off + w.n ≤ 26)) ∧
    (∀ i < 8, findWrite 3 (0 + i) (after b14b pushS).mem =
      some (.bin .add .W64 (.reg .rax) (.lit 1), i)) ∧
    (∀ i < 2, findWrite 1 (0 + i) (after b14b pushS).mem = some (.un .trunc .W16 (.reg .r8), i)) ∧
    (∀ i < 4, findWrite 1 (2 + i) (after b14b pushS).mem = some (.un .trunc .W32 (.reg .rsi), i)) := by
  decide +kernel

public theorem b14b_copy : let ws := (after b14b pushS).mem
    (∀ i < 24, findWrite 0 (2 + i) ws = some (.load 2 (8 * (i / 8)) 8, i % 8)) ∧
    (∀ i < 6, findWrite 1 (8 + i) ws = some (loadSym ws 0 0 8, 2 + i)) ∧
    (∀ i < 8, findWrite 1 (14 + i) ws = some (loadSym ws 0 8 8, i)) ∧
    (∀ i < 8, findWrite 1 (22 + i) ws = some (loadSym ws 0 16 8, i)) ∧
    (∀ i < 2, findWrite 1 (30 + i) ws =
      some (.un .trunc .W16 (.un (.zext .W16) .W32 (loadSym ws 0 24 2)), i)) := by decide +kernel

public theorem b15_facts : Quiet (after b15 regsS) ∧
    (after b15 regsS).reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by
  unfold Quiet; decide +kernel

public theorem b16_facts : EpiOk 58 slots (after b16 regsS) = true ∧ (after b16 regsS).mem = [] ∧
    (after b16 regsS).reg .rax = some (.reg .rax) := by
  decide +kernel

end NativeRustcVmX64.Layout.FormBufAddTerm
