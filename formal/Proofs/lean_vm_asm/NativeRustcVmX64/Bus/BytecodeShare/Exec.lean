module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare
public meta import NativeRustcVmX64.Sumcheck.Common

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame includes the nested return address, then share (+8), value (+32), claim (+56),
the sumcheck's initial claim (+80), point (+104), product (+200), and option/kernel (+224). -/
def slots : Slots := [(648, .rbp), (640, .r15), (632, .r14), (624, .r13), (616, .r12), (608, .rbx)]
def entryS : SState := init [664] [(.rsp, .ptr 0 656)]
def bodyS : SState := init [664] [(.rsp, .ptr 0 8)]
def outS : SState := init [664, 64] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def setS : SState := (init [664, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
  1 0 8 (.label "memset")
def KeepsB (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)
abbrev five : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]
abbrev six : List Reg64 := .rbp :: five

def WritesF (S : SState) (lo hi : Nat) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ lo ≤ w.off ∧ w.off + w.n ≤ hi)
instance (S : SState) (lo hi : Nat) : Decidable (WritesF S lo hi) := by unfold WritesF; infer_instance

def CopyW (S : SState) (rd od rs os nw : Nat) : Prop :=
  ∀ w < nw, ∀ t < 8, findWrite rd (od + 8 * w + t) S.mem = some (.load rs (os + 8 * w) 8, t)
instance (S : SState) (rd od rs os nw : Nat) : Decidable (CopyW S rd od rs os nw) := by
  unfold CopyW; infer_instance

def c1 : SBool := .not (.cmp .eq .W32 (.load 0 224 4) (.lit 1))
def c3 : SBool := .cmp .eq .W8 (.load 0 224 1) (.lit 0)
def c8 : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)

def cmpLimb (src dst : Nat) : SBool := .not (.cmp .eq .W64 (.load 0 src 8) (.load 0 dst 8))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 bodyS
sym_block run_b6 := exec b6 setS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 bodyS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 bodyS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 bodyS
sym_block run_b17 := exec b17 outS
sym_block run_b18 := exec b18 bodyS

public theorem ok_b0 : let s := after b0 entryS
    ProOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 224) ∧ s.reg .rsi = some (.reg .rsi) ∧
    s.reg .rbx = some (.reg .rdi) ∧ s.reg .rbp = some (.reg .rsi) ∧ s.reg .r12 = some (.reg .r8) ∧
    s.reg .r13 = some (.reg .rdx) ∧ s.reg .r14 = some (.reg .r9) ∧ s.reg .r15 = some (.reg .rcx) ∧
    WritesF s 608 656 := by decide +kernel

public theorem ok_b2 : let s := after b2 bodyS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 224) ∧
    s.reg .rsi = some (.reg .rbp) ∧ s.reg .rdx = some (.ptr 0 80) ∧
    s.reg .rcx = some (.lit 3) ∧ s.reg .r8 = some (.ptr 0 104) ∧ s.reg .r9 = some (.lit 4) ∧
    KeepsB s six = true ∧ CopyW s 0 8 0 232 3 ∧ CopyW s 0 80 0 232 3 ∧
    (∀ i < 12, WordW 0 (104 + 8 * i) (.lit 0) s) ∧ WritesF s 8 200 := by decide +kernel

public theorem ok_b4 : let s := after b4 bodyS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 224) ∧ s.reg .rsi = some (.reg .rbp) ∧
    KeepsB s six = true ∧ WordW 0 72 (.load 0 232 8) s ∧ WordW 0 64 (.load 0 240 8) s ∧
    WordW 0 56 (.load 0 248 8) s ∧ WritesF s 56 80 := by decide +kernel

public theorem ok_b6 : let s := after b6 setS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 224) ∧ s.reg .rbp = some (.ptr 0 224) ∧
    s.reg .rsi = some (.lit 0) ∧ s.reg .rdx = some (.lit 384) ∧ KeepsB s five = true ∧
    CopyW s 0 32 0 232 3 ∧ WritesF s 32 56 := by decide +kernel

public theorem ok_b7 : let s := after b7 bodyS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 104) ∧ s.reg .rsi = some (.lit 4) ∧
    s.reg .rdx = some (.reg .rbp) ∧ s.reg .rcx = some (.lit 16) ∧ KeepsB s six = true ∧
    WritesF s 8 8 := by decide +kernel

public theorem ok_b9 : let s := after b9 bodyS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 80) ∧ s.reg .rbp = some (.ptr 0 80) ∧
    s.reg .rsi = some (.ptr 0 224) ∧ s.reg .rdx = some (.lit 16) ∧ s.reg .rcx = some (.reg .r13) ∧
    s.reg .r8 = some (.lit 16) ∧ KeepsB s five = true ∧ WritesF s 8 8 := by decide +kernel

public theorem ok_b10 : let s := after b10 bodyS
    MidOk 656 0 slots s = true ∧ s.reg .rdi = some (.ptr 0 200) ∧
    s.reg .rsi = some (.reg .rbp) ∧ s.reg .rdx = some (.ptr 0 32) ∧ KeepsB s six = true ∧
    WritesF s 8 8 := by decide +kernel

public theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS, .cond c1 label_15) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)
public theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS, .cond c3 label_15) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem exit_b5 : exec b5 bodyS = some (after b5 bodyS, .cond c3 label_15) :=
  run_b5.trans (by rw [after_eq run_b5]; rfl)
public theorem exit_b8 : exec b8 bodyS = some (after b8 bodyS, .cond c8 label_15) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
public theorem exit_b11 : exec b11 bodyS = some (after b11 bodyS, .cond (cmpLimb 72 200) label_15) :=
  run_b11.trans (by rw [after_eq run_b11]; rfl)
public theorem exit_b12 : exec b12 bodyS = some (after b12 bodyS, .cond (cmpLimb 64 208) label_15) :=
  run_b12.trans (by rw [after_eq run_b12]; rfl)
public theorem exit_b13 : exec b13 bodyS = some (after b13 bodyS, .cond (cmpLimb 56 216) label_15) :=
  run_b13.trans (by rw [after_eq run_b13]; rfl)

public theorem ok_test : ∀ s ∈ [after b1 bodyS, after b3 bodyS, after b5 bodyS, after b8 bodyS,
    after b11 bodyS, after b12 bodyS, after b13 bodyS],
    MidOk 656 8 slots s = true ∧ s.mem = [] ∧ KeepsB s six = true := by decide +kernel

public theorem exit_b17 : exec b17 outS = some (after b17 outS, .fall) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : let s := after b17 outS
    MidOk 656 8 slots s = true ∧ KeepsB s [.r12, .r13, .r14, .r15] = true ∧
    s.reg .rbx = some (.ptr 1 0) ∧ WordW 1 0 (.lit 0) s ∧
    (∀ w ∈ s.mem, w.r = 1 ∧ w.off + w.n ≤ 8) := by decide +kernel

public theorem exit_b18 : exec b18 bodyS = some (after b18 bodyS, .ret (.load 0 656 8)) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem ok_b18 : let s := after b18 bodyS
    EpiOk 656 slots s = true ∧ s.mem = [] := by decide +kernel

end NativeRustcVmX64.Bus.BytecodeShare
