module

public import NativeRustcVmX64.Layout.Common
public import NativeRustcVmX64.Code.Vm.Evaluate
public meta import NativeRustcVmX64.Code.Vm.Evaluate
public meta import NativeRustcVmX64.Layout.Common

/-!
# `evaluate`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the frame (`Field.frameS 96`, `Field.midS 96`): the six pushes (offsets `48`-`96`),
the locals (the terms' address at `16`, their count at `24`, the sum at `32`, `40`), the call's
return-address slot at `0`, the return address above.
- `entryS` at the entry: `b0` the prologue, then `b1` (the loop's set-up) or `b11` (no terms);
- `termS` at the outer loop's head `.L3` (`b3`): the frame, term `i` (region 1, at `termAddr`);
- `colS` at a column's load `.L5` (`b9`): column `j` (region 0, at `colAddr`);
- `elemS` at a row element's load `.L7` (`b6`): the element (region 0, at `elemAddr`);
- `regsS`: blocks that touch no memory (`b4`, `b8`, `b10`);
- `Field.midS 96` at the call `.L8` (`b7`), the term's end `.L9` (`b2`) and the epilogue (`b12`).
-/

namespace NativeRustcVmX64.Layout.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Evaluate NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (after freeRegs keepsAll keepsRegs restores)

@[expose] public section

/-- At the entry. -/
abbrev entryS : SState := frameS 96

/-- `3 i`, as `leaq (%r12,%r12,2)` computes it. -/
def threeI : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))

/-- Term `i`'s address: the terms' (the frame's word `16`) plus `8 · 3 i`. -/
def termAddr : Sym := .bin .add .W64 (.load 0 16 8) (.bin .mul .W64 threeI (.lit 8))

/-- At `.L3`: the frame, term `i` (region 1). -/
def termS : SState := init [104, 24] [(.rsp, .ptr 0 8)] [] [] [(termAddr, 1, 0)]

/-- Column `j`'s address: RBX plus `2 j`. -/
def colAddr : Sym := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbp) (.lit 2))

/-- At `.L5`: column `j` (region 0). -/
def colS : SState := init [2] [] [] [] [(colAddr, 0, 0)]

/-- The row element's address: R15 plus `16 c`, computed by shifting ECX. -/
def elemAddr : Sym := .bin .add .W64 (.reg .r15) (.bin .shl .W32 (.reg .rcx) (.lit 4))

/-- At `.L7`: the row's element (region 0). -/
def elemS : SState := init [16] [] [] [] [(elemAddr, 0, 0)]

/-- Registers only. -/
def regsS : SState := init []

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(88, .rbp), (80, .r15), (72, .r14), (64, .r13), (56, .r12), (48, .rbx)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b11 := exec b11 (after b0 entryS)
sym_block run_b3 := exec b3 termS
sym_block run_b4 := exec b4 regsS
sym_block run_b9 := exec b9 colS
sym_block run_b6 := exec b6 elemS
sym_block run_b10 := exec b10 regsS
sym_block run_b7 := exec b7 (midS 96)
sym_block run_b8 := exec b8 regsS
sym_block run_b2 := exec b2 (midS 96)
sym_block run_b12 := exec b12 (midS 96)

/-- The prologue's facts, at the end of `b1` or `b11` (`S` the state there). -/
@[expose] public def EntryOk (S : SState) : Prop :=
  (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧ ∀ i < 8, findWrite 0 (p.1 + i) S.mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, S.reg r = some (.reg r)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .rdi, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.reg .rsi, i)) ∧
    S.reg .rax = some (.lit 0) ∧ S.reg .rdx = some (.lit 0)

public theorem b0_cond : (after b0 entryS).flags.zf =
    some (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) := by
  decide +kernel

public theorem b1_entry : EntryOk (after b1 (after b0 entryS)) ∧
    (after b1 (after b0 entryS)).reg .r12 = some (.lit 0) ∧
    (after b1 (after b0 entryS)).reg .r14 = some (.reg .rcx) ∧
    (after b1 (after b0 entryS)).reg .r15 = some (.reg .rdx) := by
  unfold EntryOk; decide +kernel

public theorem b11_entry : EntryOk (after b11 (after b0 entryS)) := by
  unfold EntryOk; decide +kernel

/-- The zero-extended packed degree. -/
@[expose] public def degreeS : Sym := .un (.zext .W16) .W32 (.load 1 0 2)

/-- The degree is rejected if it exceeds the packed columns' capacity. -/
@[expose] public def badDegree : SBool := .not (.cmp .ult .W64 degreeS (.lit 3))

/-- `b3`'s columns' address: `termAddr + 2` for a valid degree. -/
@[expose] public def rbxS : Sym :=
  .ite badDegree (.lit 2) (.bin .add .W64 termAddr (.lit 2))

public theorem b3_facts : keepsRegs termS (after b3 termS) (.rsp :: freeRegs slots) = true ∧
    keepsRegs termS (after b3 termS) [.r12, .r14, .r15] = true ∧
    (∀ w ∈ (after b3 termS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    (∀ w ∈ (after b3 termS).mem, w.r = 0 ∧ (w.off + w.n ≤ 16 ∨ 32 ≤ w.off)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b3 termS).mem = some (.reg .rax, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) (after b3 termS).mem = some (.reg .rdx, i)) ∧
    (after b3 termS).reg .rax = some (.load 1 8 8) ∧
    (after b3 termS).reg .rdx = some (.load 1 (8 + 8) 8) ∧
    (after b3 termS).reg .r13 = some degreeS ∧ (after b3 termS).reg .rbx = some rbxS := by
  decide +kernel

/-- The registers the inner loop keeps. -/
@[expose] public def keepI : List Reg64 := [.rax, .rdx, .rbx, .rbp, .r12, .r13, .r14, .r15]

public theorem b4_facts : keepsAll regsS (after b4 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b4 regsS) [.rax, .rdx, .rbx, .r12, .r13, .r14, .r15] = true ∧
    (after b4 regsS).reg .rbp = some (.lit 0) := by
  decide +kernel

public theorem b9_facts : keepsAll colS (after b9 colS) (freeRegs slots) = true ∧
    keepsRegs colS (after b9 colS) keepI = true ∧
    (after b9 colS).reg .rcx = some (.un (.zext .W16) .W32 (.load 0 0 2)) := by
  decide +kernel

public theorem b6_facts : keepsAll elemS (after b6 elemS) (freeRegs slots) = true ∧
    keepsRegs elemS (after b6 elemS) keepI = true ∧
    (after b6 elemS).reg .r8 = some (.load 0 0 8) ∧
    (after b6 elemS).reg .rcx = some (.load 0 (0 + 8) 8) := by
  decide +kernel

public theorem b10_facts : keepsAll regsS (after b10 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b10 regsS) keepI = true ∧
    (after b10 regsS).reg .r8 = some (.lit 0) ∧ (after b10 regsS).reg .rcx = some (.lit 0) := by
  decide +kernel

public theorem b7_call : keepsRegs (midS 96) (after b7 (midS 96)) (freeRegs slots) = true ∧
    keepsRegs (midS 96) (after b7 (midS 96)) [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧
    (after b7 (midS 96)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b7 (midS 96)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b7 (midS 96)).reg .rdi = some (.reg .rax) ∧
    (after b7 (midS 96)).reg .rsi = some (.reg .rdx) ∧
    (after b7 (midS 96)).reg .rdx = some (.reg .r8) ∧
    (after b7 (midS 96)).reg .rcx = some (.reg .rcx) := by
  decide +kernel

public theorem b8_facts : keepsAll regsS (after b8 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b8 regsS) [.rax, .rdx, .rbx, .r12, .r13, .r14, .r15] = true ∧
    (after b8 regsS).reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1)) ∧
    (after b8 regsS).flags.zf =
      some (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.reg .rbp) (.lit 1))) := by
  decide +kernel

public theorem b2_facts : keepsAll (midS 96) (after b2 (midS 96)) (freeRegs slots) = true ∧
    keepsRegs (midS 96) (after b2 (midS 96)) [.r14, .r15] = true ∧
    (after b2 (midS 96)).reg .rax = some (.bin .xor .W64 (.load 0 32 8) (.reg .rax)) ∧
    (after b2 (midS 96)).reg .rdx = some (.bin .xor .W64 (.load 0 40 8) (.reg .rdx)) ∧
    (after b2 (midS 96)).reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧
    (after b2 (midS 96)).flags.zf =
      some (.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.load 0 24 8)) := by
  decide +kernel

public theorem b12_restores : restores slots 96 (after b12 (midS 96)) = true ∧
    (after b12 (midS 96)).mem = [] ∧ (after b12 (midS 96)).reg .rax = some (.reg .rax) ∧
    (after b12 (midS 96)).reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by decide

end NativeRustcVmX64.Layout.Evaluate
