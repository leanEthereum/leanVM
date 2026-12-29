module

public import ProverX64V3Clmul.Shim.Drop.CallLoop
public meta import ProverX64V3Clmul.Shim.Drop.Env
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintVec
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintVec
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintOption
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintOption
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint

/-!
# The drops of `Vec<RHint>` and `Option<Vec<RHint>>`: their blocks, run by the symbolic executor

`drop_glue::<Vec<RHint>>` (`Isa.IsaRHintVec`) and `drop_glue::<Option<Vec<RHint>>>`
(`Isa.IsaRHintOption`) push four registers and RAX (`vF`, 40 bytes, no local) and call
`drop_glue::<RHint>` on each element (`CLoop`), then free the buffer by a tail call.

- `Vec`: `b0` the prologue, the value in R14, its buffer in RBX, its length in R12, tested; `b1`
  the cursor R15 at the buffer; the loop `b2` (the call), `b3` (the step); `b4` the capacity
  tested; `b5` the buffer freed by a tail call, `b6` the return.
- `Option`: `b0` the prologue, the capacity in R15, `None` (all ones) to the return (`b7`); `b1`
  the buffer in RBX, the length in R12, tested; `b2` the cursor R14; the loop `b3`, `b4`; `b5` the
  capacity tested; `b6` the tail call, `b7` the return.

The states each block starts in, and the facts of each run, checked by the kernel.
-/

namespace ProverX64V3Clmul.Shim.Start.RHintVecDrop

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop

@[expose] public section

/-- The drops' frame: four pushes and RAX's, no local. -/
abbrev vF : Fr := ⟨40, 0, [(.r15, 40), (.r14, 32), (.r12, 24), (.rbx, 16)]⟩

/-- The entry: region 0 the frame, region 1 the value's 24 bytes. -/
def eS : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]

/-- The frame alone. -/
def nS : SState := frS 56

/-- The value, region 1, at R14. -/
def oS : SState := init [56, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- `free`'s GOT slot, region 1. -/
def gS : SState :=
  (init [56, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8
    (.label "free")

/-- A word of region 1 tested against zero, by `testq x, x`. -/
abbrev tz (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 o 8) (.load 1 o 8)) (.lit 0)

/-- The word of region `r` at `o` compared with `0`. -/
abbrev cz (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The registers the drops neither push nor set. -/
abbrev rest2 : List Reg64 := [.r13, .rbp]

end

set_option Elab.async false

section
open ProverX64V3Clmul.Isa.IsaRHintVec

sym_part vq0 := exec b0 eS
sym_part vq1 := exec b1 nS
sym_part vq2 := exec b2 nS
sym_part vq3 := exec b3 nS
sym_part vq4 := exec b4 oS
sym_part vq5 := exec b5 gS
sym_part vq6 := exec b6 nS

public section

theorem vq0_exit : vq0.exit = .cond (tz 16) label_3 := by decide +kernel
theorem vq0_find : ∀ x ∈ vF.saved, ∀ j < 8, findWrite 0 (x.2 + j) vq0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem vq0_written : ∀ w ∈ vq0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ vF.P + 8 := by decide +kernel
theorem vq0_regs : vq0.out.reg .rsp = some (.ptr 0 8) ∧ vq0.out.reg .r14 = some (.ptr 1 0) ∧
    vq0.out.reg .rbx = some (.load 1 8 8) ∧ vq0.out.reg .r12 = some (.load 1 16 8) ∧
    ∀ r ∈ rest2, vq0.out.reg r = some (.reg r) := by decide +kernel

theorem vq1_exit : vq1.exit = .fall := by decide +kernel
theorem vq1_facts : vq1.out.mem = [] ∧ vq1.out.reg .rsp = some (.ptr 0 8) ∧
    vq1.out.reg .r15 = some (.reg .rbx) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r14, .r13, .rbp], vq1.out.reg r = some (.reg r) := by decide +kernel

theorem vq2_facts : vq2.exit = .call ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel ∧
    vq2.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧ vq2.out.reg .rsp = some (.ptr 0 0) ∧ keeps nS vq2.out = true ∧
    vq2.out.reg .rdi = some (.reg .r15) := by decide +kernel
theorem vq3_facts : vq3.exit = .cond (cntNz .r12) label_2 ∧ vq3.out.mem = [] ∧
    vq3.out.reg .r15 = some (.bin .add .W64 (.lit 40) (.reg .r15)) ∧
    vq3.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r13, .rbp], vq3.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by
  decide +kernel

theorem vq4_exit : vq4.exit = .cond (cz 1 0) label_4 := by decide +kernel
theorem vq4_facts : vq4.out.mem = [] ∧ vq4.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r15, .r13, .rbp], vq4.out.reg r = some (.reg r) := by decide +kernel

theorem vq5_exit : vq5.exit = .jump "free" := by decide +kernel
theorem vq5_facts : vq5.out.mem = [] ∧ vq5.out.reg .rsp = some (.ptr 0 ((vF.P + 8 + 0 : Nat) : Int)) ∧
    vq5.out.reg .rdi = some (.reg .rbx) ∧ (∀ x ∈ vF.saved, vq5.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ r ∈ rest2, vq5.out.reg r = some (.reg r) := by decide +kernel

theorem vq6_exit : vq6.exit = .ret (.load 0 (vF.P + 8) 8) := by decide +kernel
theorem vq6_facts : vq6.out.mem = [] ∧ vq6.out.reg .rsp = some (.ptr 0 ((vF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ vF.saved, vq6.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ r ∈ rest2, vq6.out.reg r = some (.reg r) := by decide +kernel

theorem v_entry_eq : entryOffset = b0Offset := by decide +kernel
theorem v_label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem v_label_3_eq : label_3Offset = b4Offset := by decide +kernel
theorem v_label_4_eq : label_4Offset = b6Offset := by decide +kernel

end

end

section
open ProverX64V3Clmul.Isa.IsaRHintOption

sym_part oq0 := exec b0 eS
sym_part oq1 := exec b1 oq0.out
sym_part oq2 := exec b2 nS
sym_part oq3 := exec b3 nS
sym_part oq4 := exec b4 nS
sym_part oq5 := exec b5 nS
sym_part oq6 := exec b6 gS
sym_part oq7 := exec b7 nS

public section

theorem oq0_exit : oq0.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)) label_5 := by
  decide +kernel
theorem oq0_find : ∀ x ∈ vF.saved, ∀ j < 8, findWrite 0 (x.2 + j) oq0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem oq0_written : ∀ w ∈ oq0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ vF.P + 8 := by decide +kernel
theorem oq0_regs : oq0.out.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ rest2, oq0.out.reg r = some (.reg r) := by
  decide +kernel

theorem oq1_exit : oq1.exit = .cond (tz 16) label_4 := by decide +kernel
theorem oq1_find : ∀ x ∈ vF.saved, ∀ j < 8, findWrite 0 (x.2 + j) oq1.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem oq1_written : ∀ w ∈ oq1.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ vF.P + 8 := by decide +kernel
theorem oq1_regs : oq1.out.reg .rsp = some (.ptr 0 8) ∧ oq1.out.reg .r15 = some (.load 1 0 8) ∧
    oq1.out.reg .rbx = some (.load 1 8 8) ∧ oq1.out.reg .r12 = some (.load 1 16 8) ∧
    ∀ r ∈ rest2, oq1.out.reg r = some (.reg r) := by decide +kernel

theorem oq2_exit : oq2.exit = .fall := by decide +kernel
theorem oq2_facts : oq2.out.mem = [] ∧ oq2.out.reg .rsp = some (.ptr 0 8) ∧
    oq2.out.reg .r14 = some (.reg .rbx) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r15, .r13, .rbp], oq2.out.reg r = some (.reg r) := by decide +kernel

theorem oq3_facts : oq3.exit = .call ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel ∧
    oq3.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧ oq3.out.reg .rsp = some (.ptr 0 0) ∧ keeps nS oq3.out = true ∧
    oq3.out.reg .rdi = some (.reg .r14) := by decide +kernel
theorem oq4_facts : oq4.exit = .cond (cntNz .r12) label_3 ∧ oq4.out.mem = [] ∧
    oq4.out.reg .r14 = some (.bin .add .W64 (.lit 40) (.reg .r14)) ∧
    oq4.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r15, .r13, .rbp], oq4.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by
  decide +kernel

theorem oq5_exit : oq5.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)) label_5 := by
  decide +kernel
theorem oq5_facts : oq5.out.mem = [] ∧ oq5.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15, .r13, .rbp], oq5.out.reg r = some (.reg r) := by decide +kernel

theorem oq6_exit : oq6.exit = .jump "free" := by decide +kernel
theorem oq6_facts : oq6.out.mem = [] ∧ oq6.out.reg .rsp = some (.ptr 0 ((vF.P + 8 + 0 : Nat) : Int)) ∧
    oq6.out.reg .rdi = some (.reg .rbx) ∧ (∀ x ∈ vF.saved, oq6.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ r ∈ rest2, oq6.out.reg r = some (.reg r) := by decide +kernel

theorem oq7_exit : oq7.exit = .ret (.load 0 (vF.P + 8) 8) := by decide +kernel
theorem oq7_facts : oq7.out.mem = [] ∧ oq7.out.reg .rsp = some (.ptr 0 ((vF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ vF.saved, oq7.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ r ∈ rest2, oq7.out.reg r = some (.reg r) := by decide +kernel

theorem o_entry_eq : entryOffset = b0Offset := by decide +kernel
theorem o_label_3_eq : label_3Offset = b3Offset := by decide +kernel
theorem o_label_4_eq : label_4Offset = b5Offset := by decide +kernel
theorem o_label_5_eq : label_5Offset = b7Offset := by decide +kernel

end

end

end ProverX64V3Clmul.Shim.Start.RHintVecDrop
