module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfGkrStep.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.GkrStep
public meta import NativeRustcVmX64.Sumcheck.Common

/-! # `gkr_step`'s head and exits on x86-64

The frame begins at the sumcheck call's return address. Body RSP is at offset
24, an ordinary call at 16, and the sumcheck's two stack arguments at 8 and 16.
The saved registers start at 2048. The sumcheck challenges start at 200, the
squeezed combiner at 1712, its evaluated claim at 2024, and the `Option<EW>`
result at 1736. The three child buffers reuse the space from 1736 to 2024.
-/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's saved registers. -/
def slots : Slots :=
  [(2088, .rbp), (2080, .r15), (2072, .r14), (2064, .r13), (2056, .r12), (2048, .rbx)]

def entryS : SState := init [2104] [(.rsp, .ptr 0 2096)]
def headS : SState := init [2104] [(.rsp, .ptr 0 24)]
def sS : SState := init [2104, 1592] [(.rsp, .ptr 0 24), (.rbx, .ptr 1 0)]
def s8S : SState := init [2104] [(.rsp, .ptr 0 8)]
def setS : SState :=
  (init [2104, 8] [(.rsp, .ptr 0 24)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")

/-- The writes of region 0 within the intervals. -/
def W0 (S : SState) (ivs : List (Nat × Nat)) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && ivs.any fun p ↦ decide (p.1 ≤ w.off) && decide (w.off + w.n ≤ p.2)

/-- The writes of region 0 within the intervals or of region 1 within `[lo, hi)`. -/
def W01 (S : SState) (ivs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && ivs.any fun p ↦ decide (p.1 ≤ w.off) && decide (w.off + w.n ≤ p.2))
    || (w.r == 1 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi))

def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

abbrev cs6 : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The slice length, zero for an invalid Rust buffer length. -/
def lenS : Sym := .ite (.cmp .ult .W64 (.load 1 72 8) (.lit 64)) (.load 1 72 8) (.lit 0)

def powS : Sym := .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r14))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 headS
sym_block run_b2 := exec b2 sS
sym_block run_b3 := exec b3 s8S
sym_block run_b4 := exec b4 setS
sym_block run_b5 := exec b5 headS
sym_block run_b6 := exec b6 headS
sym_block run_b7 := exec b7 headS
sym_block run_b9 := exec b9 headS
sym_block run_b28 := exec b28 headS
sym_block run_b29 := exec b29 headS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 2096 16 slots (after b0 entryS) = true ∧
    W0 (after b0 entryS) [(16, 24), (2048, 2096)] = true ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 1712) ∧
    (after b0 entryS).reg .rsi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdx) ∧
    (after b0 entryS).reg .r14 = some (.reg .rsi) ∧
    (after b0 entryS).reg .r15 = some (.reg .rdi) ∧
    (after b0 entryS).reg .r12 = some (.ptr 0 1712) := by decide +kernel

public theorem exit_b1 : exec b1 headS = some (after b1 headS,
    .call NativeRustcVmX64.Vm.PolyEval.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 2096 16 slots (after b1 headS) = true ∧
    W0 (after b1 headS) [(16, 24)] = true ∧
    (after b1 headS).reg .rdi = some (.ptr 0 2024) ∧
    (after b1 headS).reg .rsi = some (.reg .rbx) ∧
    (after b1 headS).reg .rdx = some (.lit 3) ∧
    (after b1 headS).reg .rcx = some (.reg .r12) ∧
    (after b1 headS).reg .r13 = some (.ptr 0 2024) ∧
    Keeps (after b1 headS) [.rbx, .r14, .r15] = true := by decide +kernel

public theorem exit_b2 : exec b2 sS = some (after b2 sS,
    .call NativeRustcVmX64.Vm.SumcheckOfGkrStep.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 2096 0 slots (after b2 sS) = true ∧
    W0 (after b2 sS) [(0, 24), (200, 1712)] = true ∧
    WordW 0 8 (.ptr 0 200) (after b2 sS) ∧ WordW 0 16 lenS (after b2 sS) ∧
    (after b2 sS).reg .rdi = some (.ptr 0 1736) ∧
    (after b2 sS).reg .rsi = some (.reg .r15) ∧
    (after b2 sS).reg .rdx = some (.reg .r13) ∧
    (after b2 sS).reg .rcx = some (.bin .bts .W64 (.lit 1) (.reg .r14)) ∧
    (after b2 sS).reg .r8 = some (.ite (.cmp .ult .W64 (.load 1 72 8) (.lit 64)) (.ptr 1 80) (.lit 8)) ∧
    (after b2 sS).reg .r9 = some lenS ∧
    (after b2 sS).reg .rbp = some powS ∧ (after b2 sS).reg .r12 = some lenS ∧
    (after b2 sS).reg .rbx = some (.ptr 1 0) ∧
    Keeps (after b2 sS) [.r14, .r15] = true := by decide +kernel

public theorem exit_b3 : exec b3 s8S = some (after b3 s8S,
    .cond (SBool.cmp .eq .W32 (.load 0 1736 4) (.lit 1)).not NativeRustcVmX64.Vm.GkrStep.label_14) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : MidOk 2096 24 slots (after b3 s8S) = true ∧
    (after b3 s8S).mem = [] ∧ Keeps (after b3 s8S) cs6 = true := by decide +kernel

public theorem exit_b4 : exec b4 setS = some (after b4 setS, .call "memset") :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 2096 16 slots (after b4 setS) = true ∧
    W0 (after b4 setS) [(16, 24), (104, 128)] = true ∧
    WordW 0 120 (.load 0 1744 8) (after b4 setS) ∧
    WordW 0 112 (.load 0 1752 8) (after b4 setS) ∧
    WordW 0 104 (.load 0 1760 8) (after b4 setS) ∧
    (after b4 setS).reg .rdi = some (.ptr 0 1736) ∧
    (after b4 setS).reg .rsi = some (.lit 0) ∧
    (after b4 setS).reg .rdx = some (.lit 288) ∧
    (after b4 setS).reg .r13 = some (.ptr 0 1736) ∧
    Keeps (after b4 setS) [.rbx, .rbp, .r12, .r14, .r15] = true := by decide +kernel

public theorem exit_b5 : exec b5 headS = some (after b5 headS,
    .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 2096 16 slots (after b5 headS) = true ∧
    W0 (after b5 headS) [(16, 24)] = true ∧
    (after b5 headS).reg .rdi = some (.reg .r15) ∧
    (after b5 headS).reg .rsi = some (.reg .r13) ∧
    (after b5 headS).reg .rdx = some (.reg .rbp) ∧
    Keeps (after b5 headS) cs6 = true := by decide +kernel
public theorem exit_b6 : exec b6 headS = some (after b6 headS, .cond cAl NativeRustcVmX64.Vm.GkrStep.label_14) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : MidOk 2096 24 slots (after b6 headS) = true ∧
    (after b6 headS).mem = [] ∧ Keeps (after b6 headS) cs6 = true := by decide +kernel
public theorem b8_eq : b8 = b6 := by decide
public theorem b10_eq : b10 = b6 := by decide

public theorem exit_b7 : exec b7 headS = some (after b7 headS,
    .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : MidOk 2096 16 slots (after b7 headS) = true ∧
    W0 (after b7 headS) [(16, 24)] = true ∧
    (after b7 headS).reg .rdi = some (.reg .r15) ∧
    (after b7 headS).reg .rsi = some (.ptr 0 1832) ∧
    (after b7 headS).reg .rdx = some (.reg .rbp) ∧
    Keeps (after b7 headS) cs6 = true := by decide +kernel

public theorem exit_b9 : exec b9 headS = some (after b9 headS,
    .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 2096 16 slots (after b9 headS) = true ∧
    W0 (after b9 headS) [(16, 24)] = true ∧
    (after b9 headS).reg .rdi = some (.reg .r15) ∧
    (after b9 headS).reg .rsi = some (.ptr 0 1928) ∧
    (after b9 headS).reg .rdx = some (.reg .rbp) ∧
    Keeps (after b9 headS) cs6 = true := by decide +kernel

public theorem exit_b28 : exec b28 headS = some (after b28 headS, .fall) :=
  run_b28.trans (by rw [after_eq run_b28])
public theorem ok_b28 : MidOk 2096 24 slots (after b28 headS) = true ∧
    (after b28 headS).mem = [] ∧ (after b28 headS).reg .rax = some (.lit 0) := by decide +kernel
public theorem exit_b29 : exec b29 headS = some (after b29 headS, .ret (.load 0 2096 8)) :=
  run_b29.trans (by rw [after_eq run_b29])
public theorem ok_b29 : EpiOk 2096 slots (after b29 headS) = true ∧
    (after b29 headS).mem = [] ∧ (after b29 headS).reg .rax = some (.reg .rax) := by decide +kernel

end NativeRustcVmX64.Bus.GkrStep
