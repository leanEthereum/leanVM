module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfGkrStep
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfVerifyLayer
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSumcheckRoundPoly.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfGkrStep
public meta import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfVerifyLayer
public meta import NativeRustcVmX64.Sumcheck.Common
import Mathlib.Tactic.FinCases

/-!
# The two point-fed sumcheck loops on x86-64

Both functions have the same control-flow graph and the same 256-byte symbolic frame (including
space for the nested return address). Their stack arguments, saved pointers, and register roles
are selected by `Variant`; each block certificate is checked against both ingested functions.
-/

namespace NativeRustcVmX64.Sumcheck.Point

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

inductive Variant where
  | gkr | layer

def Variant.choose (v : Variant) {α : Type} (gkr layer : α) : α :=
  match v with | .gkr => gkr | .layer => layer

abbrev code (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.code NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.code
abbrev entry (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.entryLabel NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entryLabel
abbrev loopLabel (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_2 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_2
abbrev missing (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_3 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_3
abbrev polyLabel (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_5 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_5
abbrev failLabel (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_6 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_6
abbrev doneLabel (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_8 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_8
abbrev retLabel (v : Variant) := v.choose NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_9 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_9

def blocks (v : Variant) : Fin 14 → Nat × List Directive
  | 0 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b0Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b0) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b0Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b0)
  | 1 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b1Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b1) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b1Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b1)
  | 2 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b2Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b2) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b2Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b2)
  | 3 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b3Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b3) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b3Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b3)
  | 4 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b4Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b4) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b4Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b4)
  | 5 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b5Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b5) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b5Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b5)
  | 6 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b6Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b6) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b6Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b6)
  | 7 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b7Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b7) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b7Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b7)
  | 8 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b8Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b8) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b8Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b8)
  | 9 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b9Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b9) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b9Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b9)
  | 10 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b10Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b10) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b10Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b10)
  | 11 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b11Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b11) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b11Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b11)
  | 12 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b12Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b12) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b12Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b12)
  | 13 => v.choose (NativeRustcVmX64.Vm.SumcheckOfGkrStep.b13Offset, NativeRustcVmX64.Vm.SumcheckOfGkrStep.b13) (NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b13Offset, NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b13)

abbrev offB (v : Variant) (j : Fin 14) := (blocks v j).1
abbrev b (v : Variant) (j : Fin 14) := (blocks v j).2

abbrev argN (v : Variant) : Nat := v.choose 2 1
abbrev pointO (v : Variant) : Nat := v.choose 32 24
abbrev endO (v : Variant) : Nat := v.choose 40 32
abbrev indexR (v : Variant) : Reg64 := v.choose .r12 .r15
abbrev offsetR (v : Variant) : Reg64 := v.choose .r15 .r12
abbrev claimR (v : Variant) : Reg64 := v.choose .rbp .r14
abbrev msgR (v : Variant) : Reg64 := v.choose .r14 .r13
abbrev tR (v : Variant) : Reg64 := v.choose .r13 .rbp
abbrev outR (v : Variant) : Reg64 := v.choose .rsi .rdx
abbrev pointR (v : Variant) : Reg64 := v.choose .r8 .rcx
abbrev lenR (v : Variant) : Reg64 := v.choose .r9 .r8

def slots : Slots := [(248, .rbp), (240, .r15), (232, .r14), (224, .r13), (216, .r12), (208, .rbx)]

def argAl (v : Variant) : List (Sym × Nat × Int) :=
  v.choose [(.ptr 0 264, 1, 0), (.ptr 0 272, 1, 8)] [(.ptr 0 264, 1, 0)]

def entryS (v : Variant) : SState := init [264, 8 * argN v] [(.rsp, .ptr 0 256)] (aliases := argAl v)
def bodyS (v : Variant) : SState := init [264, 8 * argN v] [(.rsp, .ptr 0 8)] (aliases := argAl v)

def pointAddr (v : Variant) : Sym := .bin .add .W64 (.load 0 (pointO v) 8) (.reg (offsetR v))
def ptAl (v : Variant) : List (Sym × Nat × Int) :=
  [(pointAddr v, 1, 0), (.bin .add .W64 (pointAddr v) (.lit 8), 1, 8),
    (.bin .add .W64 (pointAddr v) (.lit 16), 1, 16)]
def ptS (v : Variant) : SState := init [264, 24] [(.rsp, .ptr 0 8)] (aliases := ptAl v)
def slotS : SState := init [264, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
def failS : SState := init [264, 32] [(.rsp, .ptr 0 8)] (aliases := [(.load 0 8 8, 1, 0)])
def outS (v : Variant) : SState :=
  init [264, 32, 24] [(.rsp, .ptr 0 8), (claimR v, .ptr 2 0)] (aliases := [(.load 0 8 8, 1, 0)])

def argLast (v : Variant) : Sym := .load 1 (v.choose 8 0) 8
def c0 (v : Variant) : SBool := .cmp .eq .W64 (.bin .and .W64 (argLast v) (argLast v)) (.lit 0)
def c2 (v : Variant) : SBool := .not (.cmp .ult .W64 (.reg (indexR v)) (.load 0 48 8))
def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
def stride (v : Variant) : Sym := .bin .add .W64 (.lit 24) (.reg (offsetR v))
def c10 (v : Variant) : SBool := .not (.cmp .eq .W64 (.load 0 (endO v) 8) (stride v))
def span : Sym :=
  let s := Sym.bin .shl .W64 (.reg .rax) (.lit 3)
  .bin .add .W64 s (.bin .mul .W64 s (.lit 2))

def countSym (v : Variant) : Sym := v.choose (.load 0 24 8) (.lit 3)
def slotsSym (v : Variant) : Sym := v.choose (.load 1 0 8) (.load 0 40 8)
def slotAddr (v : Variant) : Sym := .bin .add .W64 (slotsSym v) (.reg (offsetR v))

def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)
def stable (v : Variant) : List Reg64 := [.rbx, claimR v, msgR v, indexR v, offsetR v]

end

set_option Elab.async false

sym_block run_g0 := exec (b .gkr 0) (entryS .gkr)
sym_block run_l0 := exec (b .layer 0) (entryS .layer)
sym_block run_g1 := exec (b .gkr 1) (bodyS .gkr)
sym_block run_l1 := exec (b .layer 1) (bodyS .layer)
sym_block run_g2 := exec (b .gkr 2) (bodyS .gkr)
sym_block run_l2 := exec (b .layer 2) (bodyS .layer)
sym_block run_g3 := exec (b .gkr 3) (ptS .gkr)
sym_block run_l3 := exec (b .layer 3) (ptS .layer)
sym_block run_g5 := exec (b .gkr 5) (bodyS .gkr)
sym_block run_l5 := exec (b .layer 5) (bodyS .layer)
sym_block run_g6 := exec (b .gkr 6) (bodyS .gkr)
sym_block run_l6 := exec (b .layer 6) (bodyS .layer)
sym_block run_g7 := exec (b .gkr 7) (bodyS .gkr)
sym_block run_l7 := exec (b .layer 7) (bodyS .layer)
sym_block run_g8 := exec (b .gkr 8) (bodyS .gkr)
sym_block run_l8 := exec (b .layer 8) (bodyS .layer)
sym_block run_g9 := exec (b .gkr 9) slotS
sym_block run_l9 := exec (b .layer 9) slotS
sym_block run_g10 := exec (b .gkr 10) (bodyS .gkr)
sym_block run_l10 := exec (b .layer 10) (bodyS .layer)
sym_block run_g11 := exec (b .gkr 11) (outS .gkr)
sym_block run_l11 := exec (b .layer 11) (outS .layer)
sym_block run_g12 := exec (b .gkr 12) failS
sym_block run_l12 := exec (b .layer 12) failS
sym_block run_g13a := exec (b .gkr 13) (after (b .gkr 11) (outS .gkr))
sym_block run_l13a := exec (b .layer 13) (after (b .layer 11) (outS .layer))
sym_block run_g13b := exec (b .gkr 13) (after (b .gkr 12) failS)
sym_block run_l13b := exec (b .layer 13) (after (b .layer 12) failS)

public section

theorem Keeps.reg {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  simp only [Keeps, List.all_eq_true, beq_iff_eq] at h
  exact h r hr

section

variable [Host] {v : Variant} {k : Nat}

abbrev Pinned (v : Variant) (k : Nat) := Placed (code v) k

theorem block_at (hp : Pinned v k) (j : Fin 14) : (b v j).IsInfixAt Host.prog (k + offB v j) := by
  have atCode : (b v j).IsInfixAt (code v) (offB v j) := by
    cases v <;> fin_cases j <;> first
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b0_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b1_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b2_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b3_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b4_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b5_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b6_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b7_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b8_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b9_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b10_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b11_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b12_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfGkrStep.b13_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b0_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b1_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b2_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b3_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b4_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b5_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b6_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b7_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b8_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b9_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b10_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b11_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b12_in_code
    | exact NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.b13_in_code
  exact atCode.trans hp.1 (by
    have hn : ∀ j : Fin 14, b v j ≠ [] := by cases v <;> decide +kernel
    exact hn j)

omit [Host] in
theorem fall_next (v : Variant) (j : Fin 13) :
    offB v j.castSucc + (b v j.castSucc).length = offB v j.succ := by
  have hn : ∀ j : Fin 13, offB v j.castSucc + (b v j.castSucc).length = offB v j.succ := by
    cases v <;> decide +kernel
  exact hn j

theorem entry_at (hp : Pinned v k) : Kraken.Labels.label! (entry v) = Host.addrOf (k + offB v 0) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.entry_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entry_at

theorem loopLabel_at (hp : Pinned v k) : Kraken.Labels.label! (loopLabel v) = Host.addrOf (k + offB v 2) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_2_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_2_at

theorem missing_at (hp : Pinned v k) : Kraken.Labels.label! (missing v) = Host.addrOf (k + offB v 5) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_3_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_3_at

theorem polyLabel_at (hp : Pinned v k) : Kraken.Labels.label! (polyLabel v) = Host.addrOf (k + offB v 6) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_5_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_5_at

theorem failLabel_at (hp : Pinned v k) : Kraken.Labels.label! (failLabel v) = Host.addrOf (k + offB v 12) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_6_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_6_at

theorem doneLabel_at (hp : Pinned v k) : Kraken.Labels.label! (doneLabel v) = Host.addrOf (k + offB v 11) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_8_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_8_at

theorem retLabel_at (hp : Pinned v k) : Kraken.Labels.label! (retLabel v) = Host.addrOf (k + offB v 13) := by
  cases v
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.label_9_at
  · exact hp.label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.label_9_at

end

variable (v : Variant)

theorem exit_b0 : exec (b v 0) (entryS v) = some (after (b v 0) (entryS v), .cond (c0 v) (doneLabel v)) := by
  cases v
  · exact run_g0.trans (by rw [after_eq run_g0]; rfl)
  · exact run_l0.trans (by rw [after_eq run_l0]; rfl)

theorem ok_b0 : let A := after (b v 0) (entryS v)
    ProOk 256 8 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0) ∧
    WordW 0 8 (.reg .rdi) A ∧ WordW 0 16 (.reg .rsi) A ∧
    WordW 0 (pointO v) (.reg (pointR v)) A ∧ WordW 0 48 (.reg (lenR v)) A ∧
    WordW 0 (v.choose 24 40) (.reg (v.choose .rcx .r9)) A ∧
    A.reg (claimR v) = some (.reg .rdx) ∧ A.reg .rax = some (argLast v) := by
  cases v
  · dsimp only; rw [after_eq run_g0]; decide +kernel
  · dsimp only; rw [after_eq run_l0]; decide +kernel

theorem exit_b1 : exec (b v 1) (bodyS v) = some (after (b v 1) (bodyS v), .fall) := by
  cases v
  · exact run_g1.trans (by rw [after_eq run_g1])
  · exact run_l1.trans (by rw [after_eq run_l1])

theorem ok_b1 : let A := after (b v 1) (bodyS v)
    MidOk 256 8 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0 ∧ endO v ≤ w.off ∧ w.off + w.n ≤ endO v + 8) ∧
    WordW 0 (endO v) span A ∧ A.reg .rbx = some (.ptr 0 56) ∧ A.reg (msgR v) = some (.ptr 0 88) ∧
    A.reg (indexR v) = some (.lit 0) ∧ A.reg (offsetR v) = some (.lit 0) ∧
    Keeps A [claimR v] = true := by
  cases v
  · dsimp only; rw [after_eq run_g1]; decide +kernel
  · dsimp only; rw [after_eq run_l1]; decide +kernel

theorem exit_b2 : exec (b v 2) (bodyS v) = some (after (b v 2) (bodyS v), .cond (c2 v) (missing v)) := by
  cases v
  · exact run_g2.trans (by rw [after_eq run_g2]; rfl)
  · exact run_l2.trans (by rw [after_eq run_l2]; rfl)

theorem ok_b2 : let A := after (b v 2) (bodyS v)
    MidOk 256 8 slots A = true ∧ A.mem = [] ∧ Keeps A (stable v) = true := by
  cases v
  · dsimp only; rw [after_eq run_g2]; decide +kernel
  · dsimp only; rw [after_eq run_l2]; decide +kernel

theorem exit_b3 : exec (b v 3) (ptS v) = some (after (b v 3) (ptS v), .jump (polyLabel v)) := by
  cases v
  · exact run_g3.trans (by rw [after_eq run_g3]; rfl)
  · exact run_l3.trans (by rw [after_eq run_l3]; rfl)

theorem ok_b3 : let A := after (b v 3) (ptS v)
    MidOk 256 8 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0 ∧ 64 ≤ w.off ∧ w.off + w.n ≤ 88) ∧
    WordW 0 64 (.load 1 0 8) A ∧ WordW 0 72 (.load 1 8 8) A ∧ WordW 0 80 (.load 1 16 8) A ∧
    A.reg .rax = some (.lit 1) ∧ Keeps A (stable v) = true := by
  cases v
  · dsimp only; rw [after_eq run_g3]; decide +kernel
  · dsimp only; rw [after_eq run_l3]; decide +kernel

theorem exit_b5 : exec (b v 5) (bodyS v) = some (after (b v 5) (bodyS v), .fall) := by
  cases v
  · exact run_g5.trans (by rw [after_eq run_g5])
  · exact run_l5.trans (by rw [after_eq run_l5])

theorem ok_b5 : let A := after (b v 5) (bodyS v)
    MidOk 256 8 slots A = true ∧ A.mem = [] ∧ A.reg .rax = some (.lit 0) ∧ Keeps A (stable v) = true := by
  cases v
  · dsimp only; rw [after_eq run_g5]; decide +kernel
  · dsimp only; rw [after_eq run_l5]; decide +kernel

theorem exit_b6 : exec (b v 6) (bodyS v) = some (after (b v 6) (bodyS v),
    .call NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel) := by
  cases v
  · exact run_g6.trans (by rw [after_eq run_g6])
  · exact run_l6.trans (by rw [after_eq run_l6])

theorem ok_b6 : let A := after (b v 6) (bodyS v)
    MidOk 256 0 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 56 ≤ w.off ∧ w.off + w.n ≤ 64)) ∧
    WordW 0 56 (.reg .rax) A ∧ A.reg .rdi = some (.load 0 16 8) ∧ A.reg .rsi = some (countSym v) ∧
    A.reg .rdx = some (.reg (claimR v)) ∧ A.reg .rcx = some (.reg .rbx) ∧
    A.reg .r8 = some (.reg (msgR v)) ∧ A.reg (tR v) = some (.load 0 16 8) ∧
    Keeps A (stable v) = true := by
  cases v
  · dsimp only; rw [after_eq run_g6]; decide +kernel
  · dsimp only; rw [after_eq run_l6]; decide +kernel

theorem exit_b7 : exec (b v 7) (bodyS v) = some (after (b v 7) (bodyS v), .cond cAl (failLabel v)) := by
  cases v
  · exact run_g7.trans (by rw [after_eq run_g7]; rfl)
  · exact run_l7.trans (by rw [after_eq run_l7]; rfl)

theorem ok_b7 : let A := after (b v 7) (bodyS v)
    MidOk 256 8 slots A = true ∧ A.mem = [] ∧ Keeps A (tR v :: stable v) = true := by
  cases v
  · dsimp only; rw [after_eq run_g7]; decide +kernel
  · dsimp only; rw [after_eq run_l7]; decide +kernel

theorem exit_b8 : exec (b v 8) (bodyS v) = some (after (b v 8) (bodyS v),
    .call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) := by
  cases v
  · exact run_g8.trans (by rw [after_eq run_g8])
  · exact run_l8.trans (by rw [after_eq run_l8])

theorem ok_b8 : let A := after (b v 8) (bodyS v)
    MidOk 256 0 slots A = true ∧ (∀ w ∈ A.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    A.reg .rdi = some (.reg .rbx) ∧ A.reg .rsi = some (.reg (tR v)) ∧ A.reg .r13 = some (slotAddr v) ∧
    A.reg (v.choose .r14 .rbp) = some (.reg (msgR v)) ∧
    Keeps A [.rbx, claimR v, indexR v, offsetR v] = true := by
  cases v
  · dsimp only; rw [after_eq run_g8]; decide +kernel
  · dsimp only; rw [after_eq run_l8]; decide +kernel

theorem exit_b9 : exec (b v 9) slotS = some (after (b v 9) slotS,
    .call NativeRustcVmX64.Vm.PolyEval.entryLabel) := by
  cases v
  · exact run_g9.trans (by rw [after_eq run_g9])
  · exact run_l9.trans (by rw [after_eq run_l9])

theorem ok_b9 : let A := after (b v 9) slotS
    MidOk 256 0 slots A = true ∧ (∀ w ∈ A.mem, (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    WordW 1 0 (.load 0 56 8) A ∧ WordW 1 8 (.load 0 64 8) A ∧ WordW 1 16 (.load 0 72 8) A ∧
    A.reg .rdi = some (.reg (claimR v)) ∧ A.reg .rsi = some (.reg (v.choose .r14 .rbp)) ∧
    A.reg .rdx = some (countSym v) ∧ A.reg .rcx = some (.reg .rbx) ∧
    A.reg (msgR v) = some (.reg (v.choose .r14 .rbp)) ∧ Keeps A [.rbx, claimR v, indexR v, offsetR v] = true := by
  cases v
  · dsimp only; rw [after_eq run_g9]; decide +kernel
  · dsimp only; rw [after_eq run_l9]; decide +kernel

theorem exit_b10 : exec (b v 10) (bodyS v) = some (after (b v 10) (bodyS v),
    .cond (c10 v) (loopLabel v)) := by
  cases v
  · exact run_g10.trans (by rw [after_eq run_g10]; rfl)
  · exact run_l10.trans (by rw [after_eq run_l10]; rfl)

theorem ok_b10 : let A := after (b v 10) (bodyS v)
    MidOk 256 8 slots A = true ∧ A.mem = [] ∧ A.reg (offsetR v) = some (stride v) ∧
    A.reg (indexR v) = some (.bin .add .W64 (.reg (indexR v)) (.lit 1)) ∧
    Keeps A [.rbx, claimR v, msgR v] = true := by
  cases v
  · dsimp only; rw [after_eq run_g10]; decide +kernel
  · dsimp only; rw [after_eq run_l10]; decide +kernel

theorem exit_b11 : exec (b v 11) (outS v) = some (after (b v 11) (outS v), .jump (retLabel v)) := by
  cases v
  · exact run_g11.trans (by rw [after_eq run_g11]; rfl)
  · exact run_l11.trans (by rw [after_eq run_l11]; rfl)

theorem exit_b13a : exec (b v 13) (after (b v 11) (outS v)) =
    some (after (b v 13) (after (b v 11) (outS v)), .ret (.load 0 256 8)) := by
  cases v
  · exact run_g13a.trans (by rw [after_eq run_g13a])
  · exact run_l13a.trans (by rw [after_eq run_l13a])

theorem ok_b13a : let A := after (b v 13) (after (b v 11) (outS v))
    EpiOk 256 slots A = true ∧ (∀ w ∈ A.mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    WordW 1 0 (.lit 1) A ∧ WordW 1 8 (.load 2 0 8) A ∧ WordW 1 16 (.load 2 8 8) A ∧
    WordW 1 24 (.load 2 16 8) A := by
  cases v
  · dsimp only; rw [after_eq run_g13a]; decide +kernel
  · dsimp only; rw [after_eq run_l13a]; decide +kernel

theorem exit_b12 : exec (b v 12) failS = some (after (b v 12) failS, .fall) := by
  cases v
  · exact run_g12.trans (by rw [after_eq run_g12])
  · exact run_l12.trans (by rw [after_eq run_l12])

theorem exit_b13b : exec (b v 13) (after (b v 12) failS) =
    some (after (b v 13) (after (b v 12) failS), .ret (.load 0 256 8)) := by
  cases v
  · exact run_g13b.trans (by rw [after_eq run_g13b])
  · exact run_l13b.trans (by rw [after_eq run_l13b])

theorem ok_b13b : let A := after (b v 13) (after (b v 12) failS)
    EpiOk 256 slots A = true ∧ (∀ w ∈ A.mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    WordW 1 0 (.lit 0) A := by
  cases v
  · dsimp only; rw [after_eq run_g13b]; decide +kernel
  · dsimp only; rw [after_eq run_l13b]; decide +kernel

end

end NativeRustcVmX64.Sumcheck.Point
