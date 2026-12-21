module

public import NativeRustcVmX64.Tables.ColumnClaims.Exec
public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.PublicInputPhase
public meta import Bridge.NativeRustcVmX64.Code.Vm.PublicInputPhase
public meta import NativeRustcVmX64.Tables.ColumnClaims.Exec
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Tables.PublicInputPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PublicInputPhase NativeRustcVmX64.Transcript
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre)

@[expose] public section

/-- The frame includes the five saves, 848 bytes of locals and the outgoing return slot. -/
abbrev F : Nat := 896

def stO (o : Nat) : SState := init [F + 8] [(.rsp, .ptr 0 (o : Int))]
def pubS : SState := init [F + 8, 32] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, 0)]

def In0 (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0

def setS : SState :=
  (init [F + 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
instance (S : SState) : Decidable (In0 S) := by unfold In0; infer_instance

def WrW (S : SState) (l : List (Nat × Sym)) : Prop :=
  ∀ p ∈ l, ∀ t < 8, findWrite 0 (p.1 + t) S.mem = some (p.2, t)
instance (S : SState) (l : List (Nat × Sym)) : Decidable (WrW S l) := by
  unfold WrW; infer_instance

def slots : Slots := [(888, .r15), (880, .r14), (872, .r13), (864, .r12), (856, .rbx)]

def mleRegs (r : Reg64) : List (Reg64 × Sym) :=
  [(.rdi, .ptr 0 88), (.rsi, .lit 2), (.rdx, .ptr 0 16), (.rcx, .lit 2),
    (.r8, .ptr 0 64), (.r9, .lit 1), (r, .ptr 0 88), (.rbx, .reg .rbx), (.r14, .reg .r14)]

def mleWords (i : Nat) : List (Nat × Sym) :=
  [(16, .load 1 (8 * i) 8), (24, .lit 0), (32, .lit 0),
    (40, .load 1 (8 * i + 16) 8), (48, .lit 0), (56, .lit 0)]

def pushRegs (col : Nat) (value : Sym) : List (Reg64 × Sym) :=
  [(.rdi, .reg .rbx), (.rsi, .lit col), (.rdx, .ptr 0 112), (.rcx, .reg .r14),
    (.r8, value), (.rbx, .reg .rbx), (.r14, .reg .r14), (.r15, .reg .r15)]

abbrev zeroLabel : Label := ".Lanon.a75d6d9e6a8990b4224ef13f18552af8.0"

end

set_option Elab.async false

sym_block run_b0 := exec b0 (stO F)
sym_block run_b1 := exec b1 setS
sym_block run_b2 := exec b2 (stO 8)
sym_block run_b3 := exec b3 (stO 8)
sym_block run_b4 := exec b4 pubS
sym_block run_b5 := exec b5 (stO 8)
sym_block run_b6 := exec b6 (stO 8)
sym_block run_b7 := exec b7 pubS
sym_block run_b8 := exec b8 (stO 8)
sym_block run_b9 := exec b9 (stO 8)
sym_block run_b10 := exec b10 (stO 8)
sym_block run_b11 := exec b11 (stO 8)
sym_block run_b12 := exec b12 (stO 8)
sym_block run_b13 := exec b13 (stO 8)

public theorem ok_b0 : ProOk F 0 slots (after b0 (stO F)) = true ∧ In0 (after b0 (stO F)) ∧
    RegsAre (after b0 (stO F)) [(.rbx, .reg .rcx), (.r15, .reg .rdx), (.r14, .reg .rsi),
      (.rsi, .reg .rdi), (.rdi, .ptr 0 64)] := by decide +kernel

public theorem ok_b1 : MidOk F 0 slots (after b1 setS) = true ∧ In0 (after b1 setS) ∧
    RegsAre (after b1 setS) [(.rdi, .ptr 0 136), (.rsi, .lit 0), (.rdx, .lit 720),
      (.rbx, .reg .rbx), (.r14, .reg .r14), (.r15, .reg .r15)] := by decide +kernel

public theorem ok_b2 : MidOk F 0 slots (after b2 (stO 8)) = true ∧ In0 (after b2 (stO 8)) ∧
    RegsAre (after b2 (stO 8)) [(.rdi, .reg .r14), (.rsi, .lit 0), (.rbx, .reg .rbx),
      (.r14, .reg .r14), (.r15, .reg .r15)] := by decide +kernel

@[expose] public def lenSym : Sym := .bin .add .W64 (.reg .rax)
  (.ite (.cmp .ult .W64 (.reg .rax) (.lit 1)) (.lit 1) (.lit 0))

public theorem ok_b3 : MidOk F 8 slots (after b3 (stO 8)) = true ∧ (after b3 (stO 8)).mem = [] ∧
    RegsAre (after b3 (stO 8)) [(.r14, lenSym), (.rbx, .reg .rbx), (.r15, .reg .r15)] := by decide +kernel

public theorem ok_b4 : MidOk F 0 slots (after b4 pubS) = true ∧ In0 (after b4 pubS) ∧
    RegsAre (after b4 pubS) ((.r15, .reg .r15) :: mleRegs .r13) ∧
    WrW (after b4 pubS) (mleWords 0 ++ [(112, .load 0 64 8),
      (120, .load 0 72 8), (128, .load 0 80 8)]) ∧
    (∀ w ∈ (after b4 pubS).mem, w.off + w.n ≤ 64 ∨ 112 ≤ w.off ∧ w.off + w.n ≤ 136) := by
  decide +kernel

public theorem ok_b7 : MidOk F 0 slots (after b7 pubS) = true ∧ In0 (after b7 pubS) ∧
    RegsAre (after b7 pubS) (mleRegs .r15) ∧ WrW (after b7 pubS) (mleWords 1) ∧
    (∀ w ∈ (after b7 pubS).mem, w.off + w.n ≤ 64) := by decide +kernel

public theorem ok_b5 : MidOk F 0 slots (after b5 (stO 8)) = true ∧ In0 (after b5 (stO 8)) ∧
    RegsAre (after b5 (stO 8)) ((.r12, .lit 0) :: pushRegs 0 (.reg .r13)) := by decide +kernel

public theorem ok_b8 : MidOk F 0 slots (after b8 (stO 8)) = true ∧ In0 (after b8 (stO 8)) ∧
    RegsAre (after b8 (stO 8)) (pushRegs 1 (.reg .r15)) := by decide +kernel

public theorem ok_b10 : MidOk F 0 slots (after b10 (stO 8)) = true ∧ In0 (after b10 (stO 8)) ∧
    RegsAre (after b10 (stO 8)) (pushRegs 2 (.label zeroLabel)) := by decide +kernel

public theorem ok_b6 : MidOk F 8 slots (after b6 (stO 8)) = true ∧ (after b6 (stO 8)).mem = [] ∧
    RegsAre (after b6 (stO 8)) [(.rbx, .reg .rbx), (.r12, .reg .r12), (.r14, .reg .r14),
      (.r15, .reg .r15)] := by decide +kernel

public theorem retSlotCalls :
    (∀ w ∈ (after b1 setS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (∀ w ∈ (after b2 (stO 8)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (∀ w ∈ (after b5 (stO 8)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (∀ w ∈ (after b8 (stO 8)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (∀ w ∈ (after b10 (stO 8)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by decide +kernel

public theorem ok_b9 : MidOk F 8 slots (after b9 (stO 8)) = true ∧ (after b9 (stO 8)).mem = [] ∧
    RegsAre (after b9 (stO 8)) [(.rbx, .reg .rbx), (.r14, .reg .r14)] := by decide +kernel

public theorem ok_b11 : MidOk F 8 slots (after b11 (stO 8)) = true ∧ (after b11 (stO 8)).mem = [] ∧
    RegsAre (after b11 (stO 8)) [(.r12, .un .trunc .W32 (.reg .rax))] := by decide +kernel

public theorem ok_b12 : MidOk F 8 slots (after b12 (stO 8)) = true ∧ (after b12 (stO 8)).mem = [] ∧
    RegsAre (after b12 (stO 8)) [(.r12, .lit 0)] := by decide +kernel

public theorem ok_b13 : EpiOk F slots (after b13 (stO 8)) = true ∧ (after b13 (stO 8)).mem = [] ∧
    RegsAre (after b13 (stO 8)) [(.rax, .un .trunc .W32 (.reg .r12))] := by decide +kernel

end NativeRustcVmX64.Tables.PublicInputPhase
