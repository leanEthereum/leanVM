module

public import NativeRustcVmX64.Bus.AccumulateSide.FactsO
public import NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public meta import NativeRustcVmX64.Bus.AccumulateSide.Exec

/-!
# `accumulate_side`: the zeroing, the copy and the table loop's setup (x86-64)

What the executor's summaries say of `b13` to `b17`, checked by the kernel.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide NativeRustcVmX64.Transcript

@[expose] public section

/-- `b13`'s exit: the final packed term has been written. -/
def c13 : SBool := .cmp .eq .W64 (.reg .rax) (.lit 5760)

/-- The tables' count less one. -/
def tm1 : Sym := .bin .sub .W64 (.load 2 64 8) (.lit 1)
/-- `b16`'s exit: no table block, or more than `55`. -/
def c15 : SBool := .and (.not (.cmp .ult .W64 tm1 (.lit 54))) (.not (.cmp .eq .W64 tm1 (.lit 54)))
/-- `b16`'s RCX: the common count of the table blocks and their placements. -/
def rcx15 : Sym :=
  .ite (.not (.cmp .ult .W64 (.load 0 40 8) (.load 2 64 8))) (.load 2 64 8) (.load 0 40 8)

/-- What `b17` keeps. -/
def D16 : List (Sym × Nat) :=
  [(Rg .rbx, 13), (Rg .rbp, 14), (Rg .r8, 27), (Rg .r9, 26)] ++
    [(Lw 96, 3), (Lw 104, 5), (Lw 80, 0), (Lw 64, 20), (Lw 72, 21)] ++ Dl ++
    [(Rg .r14, 22), (Rg .r15, 23), (Rg .r12, 27), (Rg .rax, 27), (Rg .rdx, 27)]

end

public theorem exit_b13 : exec b13 zS = some (after b13 zS, .cond c13 NativeRustcVmX64.Vm.AccumulateSide.label_11) :=
  run_b13.trans (by rw [after_eq run_b13]; rfl)
public theorem ok_b13 :
    allRegs.all (fun r ↦ (after b13 zS).reg r == some (.reg r)) = true ∧
    (after b13 zS).mem.all (fun w ↦ w.r == 0 && decide (128 ≤ w.off) && decide (w.off + w.n ≤ 152))
      = true := by
  rw [after_eq run_b13]; decide +kernel

public theorem exit_b14 : exec b14 zS = some (after b14 zS, .jump NativeRustcVmX64.Vm.AccumulateSide.label_9) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 :
    allRegs.all (fun r ↦ r == .rax || (after b14 zS).reg r == some (.reg r)) = true ∧
    (after b14 zS).reg .rax = some (.bin .add .W64 (.lit 48) (.reg .rax)) ∧
    (after b14 zS).mem.all (fun w ↦ w.r == 0 && decide (152 ≤ w.off) && decide (w.off + w.n ≤ 176))
      = true := by
  rw [after_eq run_b14]; decide +kernel

public theorem exit_b15 : exec b15 copyS = some (after b15 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk F 0 slots (after b15 copyS) = true ∧
    (after b15 copyS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 8] (after b15 copyS) D12 D14 = true ∧
    (after b15 copyS).reg .rdi = some (.ptr 0 5928) ∧ (after b15 copyS).reg .rsi = some (.ptr 0 136) ∧
    (after b15 copyS).reg .rdx = some (.lit 5784) := by
  rw [after_eq run_b15]; decide +kernel

public theorem exit_b16 : exec b16 slS = some (after b16 slS, .cond c15 NativeRustcVmX64.Vm.AccumulateSide.label_12) :=
  run_b16.trans (by rw [after_eq run_b16]; rfl)
public theorem ok_b16 : MidOk F 8 slots (after b16 slS) = true ∧
    (after b16 slS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88, 952] (after b16 slS) (D14 ++ DA) D14 = true ∧
    (after b16 slS).reg .rcx = some rcx15 := by
  rw [after_eq run_b16]; decide +kernel

public theorem exit_b17 : exec b17 aS = some (after b17 aS, .fall) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : MidOk F 8 slots (after b17 aS) = true ∧
    (after b17 aS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88] (after b17 aS) (D15 ++ DA) D16 = true ∧
    content [11768, 88] (after b17 aS) (Lw 40) = some (.bin .shl .W64 (.reg .rcx) (.lit 4)) ∧
    content [11768, 88] (after b17 aS) (Lw 88) =
      some (.bin .add .W64 (.bin .mul .W64 (.load 0 16 8) (.lit 5792)) (.load 0 88 8)) := by
  rw [after_eq run_b17]; decide +kernel

end NativeRustcVmX64.Bus.AccumulateSide
