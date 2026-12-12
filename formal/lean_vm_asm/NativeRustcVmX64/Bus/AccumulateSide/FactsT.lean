module

public import NativeRustcVmX64.Bus.AccumulateSide.FactsZ
public import NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import NativeRustcVmX64.Code.Vm.BlockForm.Names
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public import NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import NativeRustcVmX64.Code.Vm.Evaluate.Names
public import NativeRustcVmX64.Code.Vm.FormBufAddScaled.Names
public import NativeRustcVmX64.Code.Vm.Names
public import NativeRustcVmX64.Code.Vm.PaddingWeight.Names
public meta import NativeRustcVmX64.Bus.AccumulateSide.Exec

/-!
# `accumulate_side`: the table loop's blocks (x86-64)

What the executor's summaries say of `b18` to `b33`, checked by the kernel. The loop's values
are `Vt`'s indices from `32` (`lpT`): `32` the offset, `33`, `34` the padding rows, `35`, `36` the
ones, `37`, `38` the selector, `39` the owner, `40` the tuple, `41` the block's form's size, `42`
the frame's terms' address, `43`, `44` the padding span, `45`, `46` the next ones, `47` the
padding's address, `48`, `49` the padding weight, `50`, `51` the selector times it, `52`, `53`
the form's value, `54`, `55` the padding row, `56`, `57` the next padding rows.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide NativeRustcVmX64.Transcript

@[expose] public section

/-- A block's writes: frame bytes below `5920`. -/
def lowW' (S : SState) : Prop := S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 5920)) = true

instance (S : SState) : Decidable (lowW' S) := by unfold lowW'; infer_instance

/-- The frame words the turn keeps throughout, with the padding rows. -/
def FTp : List (Sym × Nat) := FT ++ [(Lw 56, 33), (Lw 128, 34)]
/-- After `b18`'s call. -/
def D17 : List (Sym × Nat) := [(Rg .r12, 32), (Rg .r14, 35), (Rg .r15, 36)] ++ FTp
/-- After `b19a`. -/
def D18 : List (Sym × Nat) := D17 ++ [(Rg .r13, 37), (Rg .rbp, 38), (Rg .rdi, 40)]
/-- After `block_form`'s call. -/
def D18c : List (Sym × Nat) := D17 ++ [(Rg .r13, 37), (Rg .rbp, 38)]
/-- After `b21`. -/
def D20 : List (Sym × Nat) := D18c ++ [(Rg .rsi, 39)]
/-- After `b22`'s call. -/
def D21c : List (Sym × Nat) :=
  [(Rg .r14, 35), (Rg .r15, 36), (Rg .rbx, 37)] ++ FTp ++
    [(Lw 120, 32), (Lw 48, 39), (Lw 16, 38)]
/-- … and what `b22` computes. -/
def E21 : List (Sym × Nat) := [(Rg .r13, 41), (Rg .rbp, 42), (Rg .r12, 43), (Lw 24, 44)]
/-- After `b24a`, the values kept. -/
def D23 : List (Sym × Nat) :=
  [(Rg .r13, 41), (Rg .rbp, 42)] ++ FTp ++ [(Lw 120, 32), (Lw 16, 38), (Lw 112, 37)]
/-- … and what it computes. -/
def E23 : List (Sym × Nat) := [(Rg .r14, 45), (Rg .r15, 46), (Rg .r12, 47), (Lw 24, 44)]
/-- After `b24b`'s call (`padding_weight`). -/
def D23c : List (Sym × Nat) := D23 ++ [(Rg .r14, 45), (Rg .r15, 46), (Rg .r12, 47), (Lw 24, 44),
  (Rg .rbx, 13)]
/-- After `b25`'s call (`EW::mul`). -/
def D24c : List (Sym × Nat) := D23c
/-- After `b26`'s call (`evaluate`). -/
def D25c : List (Sym × Nat) :=
  [(Rg .r14, 45), (Rg .r15, 46), (Rg .rbp, 14), (Rg .rbx, 13)] ++ FTp ++ [(Lw 120, 32), (Lw 16, 50), (Lw 48, 51)]
/-- After `b27`'s call (`EW::mul`). -/
def D26c : List (Sym × Nat) := [(Rg .r14, 45), (Rg .r15, 46), (Rg .rbp, 14), (Rg .rbx, 13)] ++ FTp ++
  [(Lw 120, 32)]
/-- After `b28`. -/
def D27 : List (Sym × Nat) :=
  [(Rg .rbx, 13), (Rg .rbp, 14), (Rg .r8, 27), (Rg .r9, 26), (Rg .r14, 45), (Rg .r15, 46)] ++ FT

/-- `eq_above`'s arguments in `b18`. -/
def satT : Sym := .ite (.cmp .ult .W64 (.reg .rbp) (.load 2 72 8)) (.reg .r8)
  (.bin .sub .W64 (.reg .rbp) (.load 2 72 8))
def shrT : Sym := .ite (.not (.cmp .ult .W64 (.load 2 72 8) (.lit 64))) (.reg .r8)
  (.bin .shr .W64 (.load 2 80 8) (.load 2 72 8))
def aboveT : Sym := .ite (.cmp .ult .W64 (.reg .rbp) (.load 2 72 8)) (.reg .r9)
  (.bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.load 2 72 8) (.lit 4)))

/-- `b20`'s, `b23`'s exit: AL `0`. -/
def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
/-- `b21`'s exit: the owner past `5`. -/
def c20 : SBool := .and (.not (.cmp .ult .W64 (.load 1 0 8) (.lit 5)))
  (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 5)))

/-- The owner times five, in `b22`. -/
def five8 : Sym := .bin .mul .W64 five (.lit 8)
/-- `b22`'s values. -/
def r13T : Sym := .ite (.not (.cmp .ult .W64 (.load 0 5920 8) (.lit 242))) (.lit 0) (.load 0 5920 8)
def rbpT : Sym := .ite (.cmp .ult .W64 (.load 0 5920 8) (.lit 242)) (.ptr 0 5928) (.lit 8)
def slotT : Sym := .bin .add .W64 (.load 0 88 8) (.bin .mul .W64 (.reg .rsi) (.lit 17376))

/-- `b24a`'s values. -/
def sumP : Sym := .bin .add .W64 (.load 0 24 8) (.reg .r12)
def okP : SBool := .cmp .eq .W8
  (.bin .and .W8 (.bin .merge .W8 (.reg .rcx)
      (.ite (.not (.cmp .ult .W64 sumP (.reg .r12))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 sumP (.ite (.cmp .ult .W64 sumP (.lit 190)) (.lit 1) (.lit 0)))) (.lit 0)
def r12P : Sym := .ite okP (.lit 8)
  (.bin .add .W64 (.label NativeRustcVmX64.Vm.Symbols.rodata7Label)
    (.bin .shl .W64 (.reg .r12) (.lit 4)))
def lenP : Sym := .ite okP (.lit 0) (.load 0 24 8)

/-- `b28`'s exit: more table blocks. -/
def c27 : SBool := .not (.cmp .eq .W64 (.load 0 40 8) (.bin .add .W64 (.lit 16) (.load 0 120 8)))

end

public theorem low_T : lowW' (after b18 pS) ∧ lowW' (after b19a bS) ∧ lowW' (after b19b aS) ∧
    lowW' (after b20 fS) ∧ lowW' (after b21 bS) ∧ lowW' (after b22 tS) ∧ lowW' (after b23 fS) ∧
    lowW' (after b24a hS) ∧ lowW' (after b24b aS) ∧ lowW' (after b25 fS) ∧
    lowW' (after b26 aS) ∧ lowW' (after b27 fS) := by
  rw [after_eq run_b18, after_eq run_b19a, after_eq run_b19b, after_eq run_b20, after_eq run_b21,
    after_eq run_b22, after_eq run_b23, after_eq run_b24a, after_eq run_b24b, after_eq run_b25,
    after_eq run_b26, after_eq run_b27]
  decide +kernel

public theorem exit_b18 : exec b18 pS = some (after b18 pS,
    .call NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : MidOk F 0 slots (after b18 pS) = true ∧
    (after b18 pS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88, 88] (after b18 pS) (DT ++ DA) D17 = true ∧
    (after b18 pS).reg .rdi = some satT ∧ (after b18 pS).reg .rcx = some satT ∧
    (after b18 pS).reg .rsi = some shrT ∧ (after b18 pS).reg .rdx = some aboveT := by
  rw [after_eq run_b18]; decide +kernel

public theorem exit_b19a : exec b19a bS = some (after b19a bS, .fall) :=
  run_b19a.trans (by rw [after_eq run_b19a])
public theorem ok_b19a : MidOk F 8 slots (after b19a bS) = true ∧
    (after b19a bS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 16] (after b19a bS) (D17 ++ [(Rg .rax, 37), (Rg .rdx, 38)])
      (D18c ++ [(Rg .rax, 3)]) = true ∧
    (after b19a bS).reg .rdi = some (.load 1 8 8) := by
  rw [after_eq run_b19a]; decide +kernel

public theorem exit_b19b : exec b19b aS = some (after b19b aS,
    .call NativeRustcVmX64.Vm.BlockForm.entryLabel) :=
  run_b19b.trans (by rw [after_eq run_b19b])
public theorem ok_b19b : MidOk F 0 slots (after b19b aS) = true ∧
    (after b19b aS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88] (after b19b aS) (D18 ++ DA)
      (D18c ++ [(Rg .rdi, 40), (Rg .rsi, 9), (Rg .rdx, 10), (Rg .rcx, 11), (Rg .r8, 12)]) = true ∧
    (after b19b aS).reg .r9 = some (.ptr 0 5920) := by
  rw [after_eq run_b19b]; decide +kernel

public theorem exit_b20 : exec b20 fS = some (after b20 fS, .cond cAl NativeRustcVmX64.Vm.AccumulateSide.label_14) :=
  run_b20.trans (by rw [after_eq run_b20]; rfl)
public theorem exit_b23 : exec b23 fS = some (after b23 fS, .cond cAl NativeRustcVmX64.Vm.AccumulateSide.label_14) :=
  run_b23.trans (by rw [after_eq run_b23]; rfl)
public theorem ok_b20 : MidOk F 8 slots (after b20 fS) = true ∧
    (after b20 fS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768] (after b20 fS) D18c D18c = true ∧
    MidOk F 8 slots (after b23 fS) = true ∧
    (after b23 fS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768] (after b23 fS) (D21c ++ E21) (D21c ++ E21) = true := by
  rw [after_eq run_b20, after_eq run_b23]; decide +kernel

public theorem exit_b21 : exec b21 bS = some (after b21 bS, .cond c20 NativeRustcVmX64.Vm.AccumulateSide.label_18) :=
  run_b21.trans (by rw [after_eq run_b21]; rfl)
public theorem ok_b21 : MidOk F 8 slots (after b21 bS) = true ∧
    (after b21 bS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 16] (after b21 bS) D18c D18c = true ∧
    (after b21 bS).reg .rsi = some (.load 1 0 8) := by
  rw [after_eq run_b21]; decide +kernel

public theorem exit_b22 : exec b22 tS = some (after b22 tS,
    .call NativeRustcVmX64.Vm.FormBufAddScaled.entryLabel) :=
  run_b22.trans (by rw [after_eq run_b22])
public theorem ok_b22 : MidOk F 0 slots (after b22 tS) = true ∧
    (after b22 tS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 240] (after b22 tS) D20 (D21c ++ [(Rg .rcx, 37), (Rg .r8, 38)]) = true ∧
    (after b22 tS).reg .r13 = some r13T ∧ (after b22 tS).reg .rbp = some rbpT ∧
    (after b22 tS).reg .rsi = some rbpT ∧ (after b22 tS).reg .rdx = some r13T ∧
    (after b22 tS).reg .rdi = some slotT ∧
    (after b22 tS).reg .r12 = some (.loadx 1 24 five8 8) ∧
    content [11768, 240] (after b22 tS) (Lw 24) = some (.loadx 1 32 five8 8) := by
  rw [after_eq run_b22]; decide +kernel

public theorem exit_b24a : exec b24a hS = some (after b24a hS, .fall) :=
  run_b24a.trans (by rw [after_eq run_b24a])
public theorem ok_b24a : MidOk F 8 slots (after b24a hS) = true ∧
    (after b24a hS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 128] (after b24a hS) (D21c ++ E21) D23 = true ∧
    (after b24a hS).reg .r14 = some (.bin .xor .W64 (.reg .r14) (.reg .rbx)) ∧
    (after b24a hS).reg .r15 = some (.bin .xor .W64 (.reg .r15) (.load 0 16 8)) ∧
    (after b24a hS).reg .r12 = some r12P ∧
    content [11768, 128] (after b24a hS) (Lw 24) = some lenP ∧
    (after b24a hS).reg .rsi = some (.loadx 1 32 (.bin .mul .W64 (.load 0 48 8) (.lit 8)) 8) ∧
    (after b24a hS).reg .rdx = some (.loadx 1 80 (.bin .mul .W64 (.load 0 48 8) (.lit 8)) 8) := by
  rw [after_eq run_b24a]; decide +kernel

public theorem exit_b24b : exec b24b aS = some (after b24b aS,
    .call NativeRustcVmX64.Vm.PaddingWeight.entryLabel) :=
  run_b24b.trans (by rw [after_eq run_b24b])
public theorem ok_b24b : MidOk F 0 slots (after b24b aS) = true ∧
    (after b24b aS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88] (after b24b aS) (D23 ++ E23 ++ DA) D23c = true ∧
    (after b24b aS).reg .rdi = some (.load 1 56 8) ∧
    (after b24b aS).reg .rsi = some (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.load 1 64 8)))
      (.load 1 64 8) (.reg .rsi)) ∧
    (after b24b aS).reg .rdx = some (.reg .rdx) := by
  rw [after_eq run_b24b]; decide +kernel

public theorem exit_b25 : exec b25 fS = some (after b25 fS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b25.trans (by rw [after_eq run_b25])
public theorem ok_b25 : MidOk F 0 slots (after b25 fS) = true ∧
    (after b25 fS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768] (after b25 fS) (D23c ++ [(Rg .rax, 48), (Rg .rdx, 49)])
      (D23c ++ [(Rg .rdi, 37), (Rg .rsi, 38), (Rg .rdx, 48), (Rg .rcx, 49)]) = true := by
  rw [after_eq run_b25]; decide +kernel

public theorem exit_b26 : exec b26 aS = some (after b26 aS,
    .call NativeRustcVmX64.Vm.Evaluate.entryLabel) :=
  run_b26.trans (by rw [after_eq run_b26])
public theorem ok_b26 : MidOk F 0 slots (after b26 aS) = true ∧
    (after b26 aS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88] (after b26 aS) (D23c ++ [(Rg .rax, 50), (Rg .rdx, 51)] ++ DA)
      (D25c ++ [(Rg .rdi, 42), (Rg .rsi, 41), (Rg .rdx, 47), (Rg .rcx, 44)]) = true := by
  rw [after_eq run_b26]; decide +kernel

public theorem exit_b27 : exec b27 fS = some (after b27 fS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b27.trans (by rw [after_eq run_b27])
public theorem ok_b27 : MidOk F 0 slots (after b27 fS) = true ∧
    (after b27 fS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768] (after b27 fS) (D25c ++ [(Rg .rdx, 53)])
      (D26c ++ [(Rg .rdi, 50), (Rg .rsi, 51), (Rg .rcx, 53)]) = true ∧
    (after b27 fS).reg .rdx = some (.bin .xor .W64 (.reg .rax) (.lit 1)) := by
  rw [after_eq run_b27]; decide +kernel

public theorem exit_b28 : exec b28 aS = some (after b28 aS, .cond c27 NativeRustcVmX64.Vm.AccumulateSide.label_16) :=
  run_b28.trans (by rw [after_eq run_b28]; rfl)
public theorem ok_b28 : MidOk F 8 slots (after b28 aS) = true ∧
    (after b28 aS).mem.all (fun w ↦ w.r == 0) = true ∧
    trackOk [11768, 88] (after b28 aS) (D26c ++ DA ++ Dl) D27 = true ∧
    (after b28 aS).reg .rax = some (.bin .xor .W64 (.load 0 56 8) (.reg .rax)) ∧
    (after b28 aS).reg .rdx = some (.bin .xor .W64 (.load 0 128 8) (.reg .rdx)) ∧
    (after b28 aS).reg .r12 = some (.bin .add .W64 (.lit 16) (.load 0 120 8)) := by
  rw [after_eq run_b28]; decide +kernel

public theorem exit_b29 : exec b29 fS = some (after b29 fS, .jump NativeRustcVmX64.Vm.AccumulateSide.label_13) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem exit_b30 : exec b30 fS = some (after b30 fS, .fall) :=
  run_b30.trans (by rw [after_eq run_b30])
public theorem exit_b31 : exec b31 outS = some (after b31 outS, .fall) :=
  run_b31.trans (by rw [after_eq run_b31])
public theorem exit_b32 : exec b32 outS = some (after b32 outS, .ret (.load 0 11760 8)) :=
  run_b32.trans (by rw [after_eq run_b32])
public theorem ok_b29 : MidOk F 8 slots (after b29 fS) = true ∧ (after b29 fS).mem = [] ∧
    trackOk [11768] (after b29 fS) D27 D27 = true := by
  rw [after_eq run_b29]; decide +kernel
public theorem ok_b31 : MidOk F 8 slots (after b31 outS) = true ∧
    (after b31 outS).mem.all (fun w ↦ (w.r == 0 && decide (w.off = 32 ∧ w.n = 8)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 24))) = true ∧
    trackOk [11768, 24] (after b31 outS) D27 D27 = true ∧
    content [11768, 24] (after b31 outS) (Lw 32) = some (.lit 1) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b31 outS).mem =
      some (.bin .xor .W64 (.bin .xor .W64 (.load 0 64 8) (.reg .r14)) (.reg .rax), i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b31 outS).mem =
      some (.bin .xor .W64 (.bin .xor .W64 (.load 0 72 8) (.reg .r15)) (.reg .rdx), i)) := by
  rw [after_eq run_b31]; decide +kernel
public theorem ok_b32 : EpiOk F slots (after b32 outS) = true ∧
    (∀ i < 8, findWrite 1 i (after b32 outS).mem = some (.load 0 32 8, i)) ∧
    (after b32 outS).mem.all (fun w ↦ w.r == 1 && decide (w.off + w.n ≤ 8)) = true := by
  rw [after_eq run_b32]; decide +kernel

end NativeRustcVmX64.Bus.AccumulateSide
