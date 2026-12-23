module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfNextLevel
public import Bridge.NativeRustcVmX64.Code.Vm.RowsLeaf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.LanesOf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRow.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfNextLevel
public meta import NativeRustcVmX64.Sumcheck.Common
public meta import NativeRustcVmX64.Whir.Common

/-! Symbolic blocks for the v8 continuing WHIR row worker. The frame starts at
its callees' return-address slot; the body's RSP is at offset eight. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

abbrev F : Nat := 2224
abbrev frameBytes : Nat := 2240

def slots : Slots := [(2216, .rbp), (2208, .r15), (2200, .r14), (2192, .r13), (2184, .r12), (2176, .rbx)]
def entryS : SState :=
  (init [frameBytes, 8] [(.rsp, .ptr 0 F)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def bodyS : SState := init [frameBytes] [(.rsp, .ptr 0 8)]
def queryAddr : Sym := .bin .add .W64 (.load 0 80 8) (.reg .r13)
def closureS : SState := init [2232, 24] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
def b2Arg : List Directive := b2.take 1
def b2Rest : List Directive := b2.drop 1
def batchS : SState := init [frameBytes, 24] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)]
def queryS : SState := init [2232, 8] [(.rsp, .ptr 0 8)] [] [] [(queryAddr, 1, 0)]
def powerS : SState := init [frameBytes, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

def writes (S : SState) (iv : List (Nat × Nat × Nat)) : Prop :=
  ∀ w ∈ S.mem, ∃ i ∈ iv, w.r = i.1 ∧ i.2.1 ≤ w.off ∧ w.off + w.n ≤ i.2.2

instance (S : SState) (iv : List (Nat × Nat × Nat)) : Decidable (writes S iv) := by
  unfold writes
  infer_instance

def keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)
abbrev stable : List Reg64 := [.rbp, .r14, .r13]
abbrev loopRegs : List Reg64 := [.r12, .r15] ++ stable

def emptyC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)
def leafBad : SBool := .not (.cmp .eq .W64 (.reg .rax) (.lit 1))
def againC : SBool := .not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .r13)))
def batchLimb (r : Reg64) (o : Nat) : Sym := .bin .xor .W64 (.reg r) (.load 0 o 8)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2Arg := exec b2Arg bodyS
sym_block run_b2Rest := exec b2Rest closureS
sym_block run_b3 := exec b3 queryS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 bodyS
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 batchS
sym_block run_b8 := exec b8 batchS
sym_block run_b9 := exec b9 powerS
sym_block run_b10 := exec b10 bodyS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 bodyS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS, .cond emptyC label_6) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)
public theorem exit_b2Arg : exec b2Arg bodyS = some (after b2Arg bodyS, .fall) :=
  run_b2Arg.trans (by rw [after_eq run_b2Arg])
public theorem exit_b2Rest : exec b2Rest closureS = some (after b2Rest closureS, .fall) :=
  run_b2Rest.trans (by rw [after_eq run_b2Rest])
public theorem exit_b3 : exec b3 queryS = some (after b3 queryS, .call NativeRustcVmX64.Vm.RowsLeaf.entryLabel) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem exit_b4 : exec b4 bodyS = some (after b4 bodyS, .cond leafBad label_3) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem exit_b5 : exec b5 bodyS = some (after b5 bodyS, .call NativeRustcVmX64.Vm.LanesOf.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem exit_b6 : exec b6 bodyS = some (after b6 bodyS, .call NativeRustcVmX64.Vm.FoldRow.entryLabel) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem exit_b7 : exec b7 batchS = some (after b7 batchS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem exit_b8 : exec b8 batchS = some (after b8 batchS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem exit_b9 : exec b9 powerS = some (after b9 powerS, .cond againC label_2) :=
  run_b9.trans (by rw [after_eq run_b9]; rfl)
public theorem exit_b10 : exec b10 bodyS = some (after b10 bodyS, .jump label_6) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem exit_b11 : exec b11 bodyS = some (after b11 bodyS, .fall) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem exit_b12 : exec b12 bodyS = some (after b12 bodyS, .ret (.load 0 F 8)) :=
  run_b12.trans (by rw [after_eq run_b12])

public theorem ok_b0 :
    let S := after b0 entryS
    ProOk F 0 slots S = true ∧ writes S [(0, 0, 8), (0, 56, 96), (0, 2176, F)] ∧
      S.reg .r15 = some (.reg .rdx) ∧ S.reg .rdi = some (.ptr 0 1664) ∧
      S.reg .rsi = some (.lit 0) ∧ S.reg .rdx = some (.lit 512) ∧
      WordW 0 56 (.reg .rdi) S ∧ WordW 0 64 (.reg .r8) S ∧ WordW 0 72 (.reg .r9) S ∧
      WordW 0 80 (.reg .rsi) S ∧ WordW 0 88 (.reg .rcx) S := by native_decide

public theorem ok_b1 :
    let S := after b1 bodyS
    MidOk F 8 slots S = true ∧ writes S [(0, 96, 1632)] ∧
      keeps S [.r15] = true ∧ S.reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by native_decide

public theorem ok_b2Arg :
    let S := after b2Arg bodyS
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ keeps S [.r15] = true ∧
      S.reg .rax = some (.load 0 2232 8) := by native_decide

public theorem ok_b2 :
    let S := after b2Rest closureS
    MidOk F 8 slots S = true ∧ writes S [(0, 40, 56)] ∧
      S.reg .rbp = some (.load 1 0 8) ∧ S.reg .r14 = some (.load 1 8 8) ∧
      S.reg .r15 = some (.bin .shl .W64 (.reg .r15) (.lit 3)) ∧ S.reg .r13 = some (.lit 0) ∧
      S.reg .r12 = some (.ptr 0 1664) ∧ WordW 0 40 (.load 1 16 8) S ∧
      WordW 0 48 (.bin .shl .W64 (.reg .r15) (.lit 3)) S := by native_decide

public theorem ok_b3 :
    let S := after b3 queryS
    MidOk F 0 slots S = true ∧ writes S [(0, 0, 8)] ∧ keeps S loopRegs = true ∧
      S.reg .rbx = some (.load 1 0 8) ∧ S.reg .rsi = some (.load 1 0 8) ∧
      S.reg .rdi = some (.load 0 88 8) ∧ S.reg .rdx = some (.reg .r12) := by native_decide

public theorem ok_b4 :
    let S := after b4 bodyS
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ keeps S (.rdx :: .rbx :: loopRegs) = true := by native_decide

public theorem ok_b5 :
    let S := after b5 bodyS
    MidOk F 0 slots S = true ∧ writes S [(0, 0, 8)] ∧ keeps S (.rbx :: .rdx :: .r15 :: stable) = true ∧
      S.reg .rdi = some (.load 0 56 8) ∧ S.reg .rsi = some (.reg .r12) ∧
      S.reg .r12 = some (.ptr 0 96) ∧ S.reg .rcx = some (.ptr 0 96) := by native_decide

public theorem ok_b6 :
    let S := after b6 bodyS
    MidOk F 0 slots S = true ∧ writes S [(0, 0, 8)] ∧ keeps S (.rbx :: loopRegs) = true ∧
      S.reg .rdi = some (.ptr 0 1640) ∧ S.reg .rsi = some (.reg .r12) ∧ S.reg .rdx = some (.reg .rax) ∧
      S.reg .rcx = some (.load 0 64 8) ∧ S.reg .r8 = some (.load 0 72 8) := by native_decide

public theorem ok_b7 :
    let S := after b7 batchS
    MidOk F 0 slots S = true ∧ writes S [(0, 0, 8), (0, 1632, 1640)] ∧ keeps S [.r14, .r13] = true ∧
      S.reg .rbp = some (.ptr 1 0) ∧ S.reg .rbx = some (.load 1 0 8) ∧ S.reg .r15 = some (.load 1 8 8) ∧
      S.reg .r12 = some (.load 1 16 8) ∧ S.reg .rdi = some (.ptr 0 16) ∧ S.reg .rsi = some (.reg .r14) ∧
      S.reg .rdx = some (.ptr 0 1640) := by native_decide

public theorem ok_b8 :
    let S := after b8 batchS
    MidOk F 0 slots S = true ∧ writes S [(0, 0, 8), (1, 0, 24)] ∧ keeps S [.r14, .r13] = true ∧
      S.reg .rbp = some (.ptr 1 0) ∧ S.reg .r15 = some (.load 0 48 8) ∧ S.reg .r12 = some (.ptr 0 1664) ∧
      S.reg .rdi = some (.ptr 0 16) ∧ S.reg .rsi = some (.reg .r14) ∧ S.reg .rdx = some (.load 0 40 8) ∧
      WordW 1 0 (batchLimb .rbx 16) S ∧ WordW 1 8 (batchLimb .r15 24) S ∧
      WordW 1 16 (batchLimb .r12 32) S := by native_decide

public theorem ok_b9 :
    let S := after b9 powerS
    MidOk F 8 slots S = true ∧ writes S [(1, 0, 24)] ∧ keeps S [.rbp, .r15, .r12] = true ∧
      S.reg .r14 = some (.ptr 1 0) ∧ S.reg .r13 = some (.bin .add .W64 (.lit 8) (.reg .r13)) ∧
      WordW 1 0 (.load 0 16 8) S ∧ WordW 1 8 (.load 0 24 8) S ∧ WordW 1 16 (.load 0 32 8) S := by native_decide

public theorem ok_b10 :
    let S := after b10 bodyS
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ S.reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by native_decide
public theorem ok_b11 :
    let S := after b11 bodyS
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ S.reg .rax = some (.lit 0) := by native_decide
public theorem ok_b12 :
    let S := after b12 bodyS
    EpiOk F slots S = true ∧ S.mem = [] ∧ S.reg .rax = some (.reg .rax) := by native_decide

end NativeRustcVmX64.Whir.EachRowOfNextLevel
