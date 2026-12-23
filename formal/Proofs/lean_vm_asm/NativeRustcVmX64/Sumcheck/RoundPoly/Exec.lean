module

public import NativeRustcVmX64.Bus.GkrCommon
public import NativeRustcVmX64.Tables.ColumnClaims.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSumcheckRoundPoly
public meta import NativeRustcVmX64.Bus.GkrCommon
public meta import NativeRustcVmX64.Tables.ColumnClaims.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateSumcheckRoundPoly

/-! # Symbolic blocks of `sumcheck_round_poly` on x86-64 -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.TStateSumcheckRoundPoly NativeRustcVmX64.Tables.ColumnClaims

@[expose] public section

abbrev F : Nat := 144
abbrev N : Nat := roundPolyStack
abbrev M : Nat := 120

def slots : Slots := [(136, .rbp), (128, .r15), (120, .r14), (112, .r13), (104, .r12), (96, .rbx)]

def frameS (o : Nat) : SState := init [F + 8] [(.rsp, .ptr 0 (o : Int))]
def areaS (o n : Nat) (r : Reg64) : SState :=
  init [F + 8, n] [(.rsp, .ptr 0 (o : Int))] [] [] [(.reg r, 1, 0)]

def bodyS : SState := frameS 8
def msgS : SState := areaS 8 M .rbx
def claimS : SState := areaS 8 24 .r15
def entryS : SState := areaS F 8 .rcx

def localWrites (S : SState) (hi : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ hi
instance (S : SState) (hi : Nat) : Decidable (localWrites S hi) := by unfold localWrites; infer_instance

def msgWrites (S : SState) (hi lo' hi' : Nat) : Prop :=
  ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ hi) ∨ (w.r = 1 ∧ lo' ≤ w.off ∧ w.off + w.n ≤ hi')
instance (S : SState) (hi lo' hi' : Nat) : Decidable (msgWrites S hi lo' hi') := by
  unfold msgWrites; infer_instance

def storesEW (S : SState) (o : Nat) (x y z : Sym) : Prop :=
  (∀ i < 8, findWrite 1 (o + i) S.mem = some (x, i)) ∧
  (∀ i < 8, findWrite 1 (o + 8 + i) S.mem = some (y, i)) ∧
  (∀ i < 8, findWrite 1 (o + 16 + i) S.mem = some (z, i))
instance (S : SState) (o : Nat) (x y z : Sym) : Decidable (storesEW S o x y z) := by
  unfold storesEW; infer_instance

def tagZero : SBool := .cmp .eq .W8 (.load 1 0 1) (.lit 0)
def failed : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
def scalarBad : SBool := (.cmp .eq .W32 (.load 0 16 4) (.lit 1) : SBool).not

def keep (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .reg r)
def xorAt (o : Nat) (r : Reg64) : Sym := .bin .xor .W64 (.reg r) (.load 0 o 8)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 claimS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 msgS
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 msgS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 claimS
sym_block run_b11 := exec b11 msgS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 bodyS

public theorem ok_b0 : BlockOk b0 entryS (.cond tagZero label_3) (fun S ↦
    ProOk F 8 slots S = true ∧ localWrites S F ∧
    RegsAre S ([(.rbx, .reg .r8), (.r15, .reg .rdx), (.r14, .reg .rsi), (.r13, .reg .rdi)] ++
      keep [.rcx])) := by decide +kernel

public theorem ok_b1 : MidOk F 0 slots (after b1 bodyS) = true ∧ localWrites (after b1 bodyS) 8 ∧
    RegsAre (after b1 bodyS) ([(.r12, .reg .rcx), (.rbp, .bin .add .W64 (.reg .rbx) (.lit 24)),
      (.rsi, .bin .add .W64 (.reg .rbx) (.lit 24)), (.rdi, .reg .r13),
      (.rdx, .bin .sub .W64 (.reg .r14) (.lit 1)), (.r14, .bin .sub .W64 (.reg .r14) (.lit 1))] ++
      keep [.rbx, .r15]) := by decide +kernel

public theorem ok_check (b : List Directive) (h : b = b2 ∨ b = b9) :
    BlockOk b bodyS (.cond failed label_5) (fun S ↦ MidOk F 8 slots S = true ∧
      S.mem = [] ∧ KeptBut S [.rsp]) := by
  rcases h with rfl | rfl <;> decide +kernel

public theorem ok_b3 : MidOk F 0 slots (after b3 claimS) = true ∧ localWrites (after b3 claimS) 8 ∧
    RegsAre (after b3 claimS) ([(.r12, .bin .add .W64 (.lit 8) (.reg .r12)),
      (.rsi, .reg .rbp), (.rdi, .ptr 0 16), (.rdx, .reg .r14),
      (.r13, .load 1 0 8), (.rbp, .load 1 8 8), (.r15, .load 1 16 8)] ++ keep [.rbx]) := by
  decide +kernel

public theorem ok_b4 : MidOk F 0 slots (after b4 bodyS) = true ∧ localWrites (after b4 bodyS) 8 ∧
    RegsAre (after b4 bodyS) ([(.rdi, .ptr 0 48), (.rsi, .reg .r12), (.rdx, .ptr 0 16)] ++
      keep [.rbx, .r13, .rbp, .r15]) := by decide +kernel

public theorem ok_b5 : MidOk F 8 slots (after b5 msgS) = true ∧ msgWrites (after b5 msgS) 0 0 24 ∧
    RegsAre (after b5 msgS) [(.rax, .bin .merge .W8 (.reg .rax) (.lit 1))] ∧
    storesEW (after b5 msgS) 0 (xorAt 48 .r13) (xorAt 56 .rbp) (xorAt 64 .r15) := by
  decide +kernel

public theorem ok_b6 : MidOk F 0 slots (after b6 bodyS) = true ∧ localWrites (after b6 bodyS) 8 ∧
    RegsAre (after b6 bodyS) ([(.rdi, .ptr 0 16), (.rsi, .reg .r13)] ++ keep [.rbx, .r13, .r14, .r15]) := by
  decide +kernel

public theorem ok_b7 : BlockOk b7 bodyS (.cond scalarBad label_5) (fun S ↦
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ KeptBut S [.rsp]) := by decide +kernel

public theorem ok_b8 : MidOk F 0 slots (after b8 msgS) = true ∧ msgWrites (after b8 msgS) 96 0 24 ∧
    RegsAre (after b8 msgS) ([(.r14, .bin .add .W64 (.lit (2^64 - 2)) (.reg .r14)),
      (.rdx, .bin .add .W64 (.lit (2^64 - 2)) (.reg .r14)), (.r12, .bin .add .W64 (.reg .rbx) (.lit 48)),
      (.rsi, .bin .add .W64 (.reg .rbx) (.lit 48)), (.rdi, .reg .r13)] ++ keep [.rbx, .r15]) ∧
    storesEW (after b8 msgS) 0 (.load 0 24 8) (.load 0 32 8) (.load 0 40 8) := by decide +kernel

public theorem ok_b10 : MidOk F 0 slots (after b10 claimS) = true ∧ localWrites (after b10 claimS) 8 ∧
    RegsAre (after b10 claimS) ([(.rsi, .reg .r12), (.rdi, .ptr 0 16), (.rdx, .reg .r14),
      (.r13, .load 1 0 8), (.rbp, .load 1 8 8), (.r15, .load 1 16 8)] ++ keep [.rbx]) := by decide +kernel

public theorem ok_b11 : MidOk F 8 slots (after b11 msgS) = true ∧ msgWrites (after b11 msgS) 0 24 48 ∧
    RegsAre (after b11 msgS) [(.rax, .bin .merge .W8 (.reg .rax) (.lit 1))] ∧
    storesEW (after b11 msgS) 24 (xorAt 16 .r13) (xorAt 24 .rbp) (xorAt 32 .r15) := by decide +kernel

public theorem ok_b12 : MidOk F 8 slots (after b12 bodyS) = true ∧ (after b12 bodyS).mem = [] ∧
    RegsAre (after b12 bodyS) [(.rax, .lit 0)] := by decide +kernel

public theorem ok_b13 : EpiOk F slots (after b13 bodyS) = true ∧ (after b13 bodyS).mem = [] ∧
    RegsAre (after b13 bodyS) [(.rax, .reg .rax)] := by decide +kernel

end NativeRustcVmX64.Sumcheck.RoundPoly
