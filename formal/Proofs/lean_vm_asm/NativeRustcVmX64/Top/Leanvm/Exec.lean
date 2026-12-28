module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Layout.BuildFrame
public import Bridge.NativeRustcVmX64.Code.Vm.LeanvmVerify
public import Bridge.NativeRustcVmX64.Code.Vm.Verify.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.LeanvmVerify
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `leanvm_verify`'s blocks, run by the symbolic executor (x86-64)

Region 0 the frame: the 48 bytes below the entry's RSP and the return address (RBX pushed at
offset `40`; RSP at offset `48` before the prologue, at `8` in the body, the public input copied to
offsets `8` to `39`, a callee's return address at `0`). `entryS` at the entry and up to the
prologue, region 1 the context at RDI (`b0`: the proof's length and the program's word count,
tested below `2^32`; `b1`: the working area's count; `b2`, `b3`: the working area and the program
nonzero and aligned; `b4`: the prologue, the public input's words, the proof's length tested);
`ctxS` in the body with the context (`b5`: the proof's address); `retS` before the prologue
(`b7`, `b8`: `0`, return); `bodyS` elsewhere (`b9`: the empty proof's dangling address; `b10`:
the header's test; `b6`, `b11`: `0`, return; `b12`: the public input, `call verify`; `b13`: the
verdict, return).
-/

namespace NativeRustcVmX64.Top.Leanvm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LeanvmVerify NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps)

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(40, .rbx)]

def entryS : SState := init [56, 80] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def retS : SState := init [56] [(.rsp, .ptr 0 48)]
def ctxS : SState := init [56, 80] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
def bodyS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- An area's test (`b2`, `b3`): the word at the context's offset `o` zero or misaligned. -/
def areaBad (r₁ r₂ : Reg64) (o : Nat) : SBool :=
  (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg r₁)
    (.ite (SBool.cmp .eq .W8 (.bin .and .W8 (.load 1 o 8) (.lit 7)) (.lit 0)).not (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg r₂) (.ite (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 o 8)
      (.load 1 o 8)) (.lit 0)) (.lit 1) (.lit 0)))) (.lit 0)).not

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 entryS
sym_block run_b3 := exec b3 entryS
sym_block run_b4 := exec b4 entryS
sym_block run_b5 := exec b5 ctxS
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 retS
sym_block run_b8 := exec b8 retS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 bodyS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 bodyS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond
    (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 24 8) (.load 1 8 8)) (.lit 32))
      (.lit 0)).not label_4) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 entryS = some (after b1 entryS, .cond
    (SBool.cmp .ult .W64 (.load 1 72 8) (.lit 100196)) label_4) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 : exec b2 entryS = some (after b2 entryS, .cond (areaBad .rcx .rax 64)
    label_3) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)
public theorem exit_b3 : exec b3 entryS = some (after b3 entryS, .cond (areaBad .rdx .rcx 16)
    label_3) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem exit_b4 : exec b4 entryS = some (after b4 entryS, .cond
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)) label_7) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem exit_b5 : exec b5 ctxS = some (after b5 ctxS, .cond
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).not label_8) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem exit_b6 : exec b6 bodyS = some (after b6 bodyS, .ret (.load 0 48 8)) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem exit_b7 : exec b7 retS = some (after b7 retS, .fall) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem exit_b8 : exec b8 retS = some (after b8 retS, .ret (.load 0 48 8)) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem exit_b9 : exec b9 bodyS = some (after b9 bodyS, .fall) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem exit_b10 : exec b10 bodyS = some (after b10 bodyS, .cond
    (SBool.cmp .ult .W64 (.reg .rsi) (.lit 5)).not label_12) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem exit_b11 : exec b11 bodyS = some (after b11 bodyS, .ret (.load 0 48 8)) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem exit_b12 : exec b12 bodyS =
    some (after b12 bodyS, .call NativeRustcVmX64.Vm.Verify.entryLabel) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem exit_b13 : exec b13 bodyS = some (after b13 bodyS, .ret (.load 0 48 8)) :=
  run_b13.trans (by rw [after_eq run_b13])

public theorem ok_b0 : MidOk 48 48 [] (after b0 entryS) = true ∧ (after b0 entryS).mem = [] ∧
    (after b0 entryS).reg .rax = some (.lit 0) ∧
    (after b0 entryS).reg .rsi = some (.load 1 24 8) ∧
    (after b0 entryS).reg .r8 = some (.load 1 8 8) ∧
    (after b0 entryS).reg .rdi = some (.ptr 1 0) := by
  decide +kernel

public theorem ok_b1 : MidOk 48 48 [] (after b1 entryS) = true ∧ (after b1 entryS).mem = [] ∧
    Keeps (after b1 entryS) [.rax, .rsi, .r8] ∧ (after b1 entryS).reg .rdi = some (.ptr 1 0) := by
  decide +kernel

public theorem ok_b2 : MidOk 48 48 [] (after b2 entryS) = true ∧ (after b2 entryS).mem = [] ∧
    (after b2 entryS).reg .r9 = some (.load 1 64 8) ∧
    Keeps (after b2 entryS) [.rsi, .r8] ∧ (after b2 entryS).reg .rdi = some (.ptr 1 0) := by
  decide +kernel

public theorem ok_b3 : MidOk 48 48 [] (after b3 entryS) = true ∧ (after b3 entryS).mem = [] ∧
    (after b3 entryS).reg .rax = some (.load 1 16 8) ∧
    Keeps (after b3 entryS) [.rsi, .r8, .r9] ∧ (after b3 entryS).reg .rdi = some (.ptr 1 0) := by
  decide +kernel

public theorem ok_b4 : ProOk 48 8 slots (after b4 entryS) = true ∧
    (∀ w ∈ (after b4 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    (after b4 entryS).reg .rdx = some (.load 1 32 8) ∧
    (after b4 entryS).reg .r10 = some (.load 1 40 8) ∧
    (after b4 entryS).reg .r11 = some (.load 1 48 8) ∧
    (after b4 entryS).reg .rbx = some (.load 1 56 8) ∧
    (after b4 entryS).reg .rdi = some (.ptr 1 0) ∧
    Keeps (after b4 entryS) [.rax, .rsi, .r8, .r9] := by
  decide +kernel

public theorem ok_b5 : MidOk 48 8 slots (after b5 ctxS) = true ∧ (after b5 ctxS).mem = [] ∧
    (after b5 ctxS).reg .rcx = some (.load 1 0 8) ∧
    Keeps (after b5 ctxS) [.rax, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx] := by
  decide +kernel

public theorem ok_b6 : EpiOk 48 slots (after b6 bodyS) = true ∧ (after b6 bodyS).mem = [] ∧
    (after b6 bodyS).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem ok_b7 : MidOk 48 48 [] (after b7 retS) = true ∧ (after b7 retS).mem = [] ∧
    (after b7 retS).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem ok_b8 : EpiOk 48 [] (after b8 retS) = true ∧ (after b8 retS).mem = [] ∧
    (after b8 retS).reg .rax = some (.reg .rax) := by
  decide +kernel

public theorem ok_b9 : MidOk 48 8 slots (after b9 bodyS) = true ∧ (after b9 bodyS).mem = [] ∧
    (after b9 bodyS).reg .rcx = some (.lit 1) ∧
    Keeps (after b9 bodyS) [.rax, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx] := by
  decide +kernel

public theorem ok_b10 : MidOk 48 8 slots (after b10 bodyS) = true ∧ (after b10 bodyS).mem = [] ∧
    Keeps (after b10 bodyS) [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx] := by
  decide +kernel

public theorem ok_b11 : EpiOk 48 slots (after b11 bodyS) = true ∧ (after b11 bodyS).mem = [] ∧
    (after b11 bodyS).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem ok_b12 : MidOk 48 0 slots (after b12 bodyS) = true ∧
    (∀ w ∈ (after b12 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b12 bodyS).mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b12 bodyS).mem = some (.reg .r10, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b12 bodyS).mem = some (.reg .r11, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b12 bodyS).mem = some (.reg .rbx, i)) ∧
    (after b12 bodyS).reg .rdx = some (.ptr 0 8) ∧
    (after b12 bodyS).reg .rdi = some (.reg .rax) ∧
    Keeps (after b12 bodyS) [.rcx, .rsi, .r8, .r9] := by
  decide +kernel

public theorem ok_b13 : EpiOk 48 slots (after b13 bodyS) = true ∧ (after b13 bodyS).mem = [] ∧
    (after b13 bodyS).reg .rax = some (.un (.zext .W8) .W32 (.reg .rax)) := by
  decide +kernel

end NativeRustcVmX64.Top.Leanvm
