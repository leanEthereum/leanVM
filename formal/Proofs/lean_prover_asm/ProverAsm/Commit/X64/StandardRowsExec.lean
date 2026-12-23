module

public import ProverAsm.Commit.X64.StandardCall
public meta import ProverAsm.Commit.X64.StandardCall

/-!
# `standard`'s rows' set-up, run by the symbolic executor

From `b18` (`.LBB615_17`) to `memcpy`: `b18` computes the rows' word count `N = dim (dim + 1) / 2` and stores
`dim + 1`; `b19` calls `malloc(8 N)` through its GOT slot; `b20` checks the block is not null (else `b140` calls
`handle_error`), `b21` keeps it in R8; `b22` to `b24` store the vector's capacity, pointer and length and check
`dim ≤ N` and `dim ≠ 0`; `b25` calls `memcpy` of the basis to the block's start.

A block that calls through a GOT slot runs in `gotS l`: region 0 the frame, region 1 the slot (read-only, its word
`l`'s address).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

@[expose] public section

/-- At a block that calls `l` through its GOT slot: the frame, the slot. -/
def gotS (l : Label) : SState :=
  (initRo [1] [6648, 8] [(.rsp, .ptr 0 8)] [(gotLabel l, 1)]).withKnownBytes 1 0 8 (.label l)

/-- The rows' word count as `b18` computes it from `dim` at `(%rsp)`. -/
def nS : Sym := .bin .shr .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 8 8) (.lit 1)) (.load 0 8 8)) (.lit 1)

end

set_option Elab.async false

sym_part r18 := exec b18 (gotS "malloc")
sym_part r19 := exec b19 (after b18 (gotS "malloc"))
sym_part r20 := exec b20 frameS
sym_part r21 := exec b21 (after b20 frameS)
sym_part r22 := exec b22 frameS
sym_part r23 := exec b23 (after b22 frameS)
sym_part r24 := exec b24 (after b23 (after b22 frameS))
sym_part r25 := exec b25 (gotS "memcpy")
sym_part stop2 := exec b140 frameS

public section

theorem r18_after : after b18 (gotS "malloc") = r18.out := by rw [after, r18.run]
theorem r20_after : after b20 frameS = r20.out := by rw [after, r20.run]
theorem r22_after : after b22 frameS = r22.out := by rw [after, r22.run]
theorem r23_after : after b23 (after b22 frameS) = r23.out := by rw [after, r23.run]

theorem r18_exit : r18.exit = .cond (.cmp .eq .W64 nS (.lit 0)) label_20 := by decide +kernel
theorem r19_exit : r19.exit = .call "malloc" := by decide +kernel
theorem r19_out : r19.out.reg .rbx = some nS ∧ r19.out.reg .rdi = some (.bin .mul .W64 nS (.lit 8)) ∧
    r19.out.reg .r14 = some (.bin .mul .W64 nS (.lit 8)) ∧ r19.out.reg .rsp = some (.ptr 0 0) ∧
    (∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], r19.out.reg r = some (.reg r)) ∧
    r19.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 112, 8, .bin .add .W64 (.load 0 8 8) (.lit 1)⟩] := by decide +kernel

theorem r20_exit : r20.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) label_110 := by
  decide +kernel
theorem r20_out : (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], r20.out.reg r = some (.reg r)) ∧
    r20.out.reg .rsp = some (.ptr 0 8) ∧ r20.out.mem = [] := by decide +kernel
theorem r21_exit : r21.exit = .fall := by decide +kernel
theorem r21_out : r21.out.reg .r8 = some (.reg .rax) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], r21.out.reg r = some (.reg r)) ∧
    r21.out.reg .rsp = some (.ptr 0 8) ∧ r21.out.mem = [] := by decide +kernel

theorem r22_exit : r22.exit = .cond (.and (.not (.cmp .ult .W64 (.load 0 8 8) (.reg .rbx)))
    (.not (.cmp .eq .W64 (.load 0 8 8) (.reg .rbx)))) label_104 := by decide +kernel
theorem r23_exit : r23.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 8 8) (.load 0 8 8)) (.lit 0)) label_33 := by
  decide +kernel
theorem r24_exit : r24.exit = .fall := by decide +kernel
theorem r24_out : r24.out.reg .r13 = some (.lit 0) ∧
    (∀ r ∈ [Reg64.r8, .rbx, .rbp, .r12, .r14, .r15], r24.out.reg r = some (.reg r)) ∧
    r24.out.reg .rsp = some (.ptr 0 8) ∧
    r24.out.mem = [⟨0, 464, 8, .lit 0⟩, ⟨0, 456, 8, .reg .r8⟩, ⟨0, 448, 8, .reg .rbx⟩] := by decide +kernel

theorem r25_exit : r25.exit = .call "memcpy" := by decide +kernel
theorem r25_out : r25.out.reg .rbx = some (.reg .r8) ∧ r25.out.reg .rdx = some (.reg .r12) ∧
    r25.out.reg .rsi = some (.load 0 16 8) ∧
    r25.out.reg .rdi = some (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r13) (.lit 8))) ∧
    r25.out.reg .rsp = some (.ptr 0 0) ∧
    (∀ r ∈ [Reg64.r8, .rbp, .r12, .r13, .r14, .r15], r25.out.reg r = some (.reg r)) ∧
    r25.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

theorem stop2_exit : stop2.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" := by decide +kernel
theorem stop2_out : stop2.out.reg .rsp = some (.ptr 0 0) ∧ stop2.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

end

end ProverAsm.Commit.X64.Standard
