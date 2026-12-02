module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Update.Names
public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.Turn
public import NativeRustcX64.XmssVerify.Bottom

/-!
# `xmss_verify`: a turn of the loop over the bottom layer's path (x86-64)

Block 6 (the head, `.LXmssVerify_4`): the children of the current node at `544` and the path
node at `R12` stored at `72` in the order bit `z` of the key index says, the address at `24`,
`RBP` to `z + 1`, `memset` of the hasher at `136`. Blocks 7 to 11: the node's hash
(`hashNode`). Block 12: its first 16 bytes to the current node, `R12` to the next path node, back
to block 6 until `RBP = 16` (`turn0`).
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash NativeRustc NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- `RBP + 1`. -/
def rbp1 : Sym := .bin .add .W64 (.reg .rbp) (.lit 1)

end

public section

theorem st9_regs : (after b6 st9).reg .rdi = some (.ptr 0 136) ∧
    (after b6 st9).reg .rsi = some (.lit 0) ∧ (after b6 st9).reg .rdx = some (.lit 344) ∧
    (after b6 st9).reg .rsp = some (.ptr 0 16) ∧ (after b6 st9).reg .rbp = some rbp1 ∧
    (after b6 st9).reg .r14 = some (.ptr 0 544) ∧ (after b6 st9).reg .r12 = some (.ptr 1 0) ∧
    (after b6 st9).reg .rbx = some (.ptr 0 136) ∧ (after b6 st9).reg .r15 = some (.reg .r15) ∧
    writesBelow (after b6 st9) [(0, 120)] = true ∧
    (∀ w ∈ (after b6 st9).mem, w.r = 0 ∧ (w.off + w.n ≤ 40 ∨ 72 ≤ w.off)) := by
  decide +kernel

theorem st9_children :
    (∀ t < 8, findWrite 0 (72 + t) (after b6 st9).mem =
      some (.ite (bitC .r15 (.reg .rbp)) (.load 0 544 8) (.load 1 0 8), t)) ∧
    (∀ t < 8, findWrite 0 (80 + t) (after b6 st9).mem =
      some (.ite (bitC .r15 (.reg .rbp)) (.load 0 552 8) (.load 1 8 8), t)) ∧
    (∀ t < 8, findWrite 0 (88 + t) (after b6 st9).mem =
      some (.ite (bitC .r15 (.reg .rbp)) (.load 1 0 8) (.load 0 544 8), t)) ∧
    (∀ t < 8, findWrite 0 (96 + t) (after b6 st9).mem =
      some (.ite (bitC .r15 (.reg .rbp)) (.load 1 8 8) (.load 0 552 8), t)) := by
  decide +kernel

theorem st9_addr :
    (∀ t < 4, findWrite 0 (24 + t) (after b6 st9).mem = some (loW .r15 rbp1, t)) ∧
    (∀ t < 2, findWrite 0 (28 + t) (after b6 st9).mem = some (.un .trunc .W16 rbp1, t)) ∧
    (∀ t < 1, findWrite 0 (30 + t) (after b6 st9).mem =
      some (.un .trunc .W8 (.bin .shr .W32 (.un .trunc .W32 rbp1) (.lit 16)), t)) ∧
    (∀ t < 1, findWrite 0 (31 + t) (after b6 st9).mem = some (.lit 3, t)) ∧
    (∀ t < 8, findWrite 0 (32 + t) (after b6 st9).mem = some (.lit 0, t)) := by
  decide +kernel

theorem run_b7' : exec b7 stH = some (after b7 stH, .call NativeRustcX64.Common.Update.entryLabel) := by
  rw [after_eq run_b7]; exact run_b7

theorem run_b8' : exec b8 stH = some (after b8 stH, .call NativeRustcX64.Common.Update.entryLabel) := by
  rw [after_eq run_b8]; exact run_b8

theorem run_b9' : exec b9 stH = some (after b9 stH, .call NativeRustcX64.Common.Memcpy.entryLabel) := by
  rw [after_eq run_b9]; exact run_b9

theorem run_b10' : exec b10 stH1 = some (after b10 stH1, .call NativeRustcX64.Common.Update.entryLabel) := by
  rw [after_eq run_b10]; exact run_b10

theorem run_b11' : exec b11 stH1 = some (after b11 stH1, .call NativeRustcX64.Common.Finalize.entryLabel) := by
  rw [after_eq run_b11]; exact run_b11

theorem f10 : (writesBelow (after b7 stH) [(0, 24)] = true ∧ keepsBut .r13 stH (after b7 stH) = true ∧
      (after b7 stH).reg .rsp = some (.ptr 0 16)) ∧ (after b7 stH).reg .rdi = some (.ptr 0 136) ∧
    (after b7 stH).reg .rsi = some (.ptr 0 56) ∧ (after b7 stH).reg .rdx = some (.lit 16) := by
  decide +kernel

theorem f11 : (writesBelow (after b8 stH) [(0, 24)] = true ∧ keepsBut .r13 stH (after b8 stH) = true ∧
      (after b8 stH).reg .rsp = some (.ptr 0 16)) ∧ (after b8 stH).reg .rdi = some (.ptr 0 136) ∧
    (after b8 stH).reg .rsi = some (.ptr 0 24) ∧ (after b8 stH).reg .rdx = some (.lit 16) := by
  decide +kernel

theorem f12 : (writesBelow (after b9 stH) [(0, 24)] = true ∧ keepsBut .r13 stH (after b9 stH) = true ∧
      (after b9 stH).reg .rsp = some (.ptr 0 16)) ∧ (after b9 stH).reg .rdi = some (.ptr 0 560) ∧
    (after b9 stH).reg .rsi = some (.ptr 0 136) ∧ (after b9 stH).reg .rdx = some (.lit 344) ∧
    (after b9 stH).reg .rbx = some (.ptr 0 136) ∧ (after b9 stH).reg .r13 = some (.ptr 0 560) := by
  decide +kernel

theorem f13 : (writesBelow (after b10 stH1) [(0, 24)] = true ∧
      keepsBut .r13 stH1 (after b10 stH1) = true ∧ (after b10 stH1).reg .rsp = some (.ptr 0 16)) ∧
    (after b10 stH1).reg .rdi = some (.ptr 0 560) ∧ (after b10 stH1).reg .rsi = some (.ptr 0 72) ∧
    (after b10 stH1).reg .rdx = some (.lit 32) ∧ (after b10 stH1).reg .r13 = some (.ptr 0 560) := by
  decide +kernel

theorem f14 : (writesBelow (after b11 stH1) [(0, 24)] = true ∧
      keepsBut .r13 stH1 (after b11 stH1) = true ∧ (after b11 stH1).reg .rsp = some (.ptr 0 16)) ∧
    (after b11 stH1).reg .rdi = some (.ptr 0 136) ∧ (after b11 stH1).reg .rsi = some (.ptr 0 560) := by
  decide +kernel

/-- Another turn: `RBP ≠ 16`. -/
theorem run_b12' : exec b12 st15 = some (after b12 st15,
    .cond (.not (.cmp .eq .W64 (.reg .rbp) (.lit 16))) NativeRustcX64.Xmss.XmssVerify.label_2) := by
  rw [after_eq run_b12]; exact run_b12

theorem st15_facts : (after b12 st15).reg .rsp = some (.ptr 0 24) ∧
    (after b12 st15).reg .r12 = some (.ptr 1 16) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r15], (after b12 st15).reg r = some (.reg r)) ∧
    writesBelow (after b12 st15) [(0, 560)] = true ∧
    (∀ w ∈ (after b12 st15).mem, w.r = 0 ∧ (w.off + w.n ≤ 24 ∨ 544 ≤ w.off)) ∧
    (∀ t < 8, findWrite 0 (544 + t) (after b12 st15).mem = some (.load 0 136 8, t)) ∧
    (∀ t < 8, findWrite 0 (552 + t) (after b12 st15).mem = some (.load 0 144 8, t)) := by
  decide +kernel

end

end NativeRustcX64.Xmss.XmssVerify
