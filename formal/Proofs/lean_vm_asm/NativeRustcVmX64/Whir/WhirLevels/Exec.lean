module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.WhirLevels
public import Bridge.NativeRustcVmX64.Code.Vm.FinalLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRounds.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NextLevel.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.WhirLevels
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Sumcheck.Common

/-! `whir_levels`' 144-byte frame includes the outgoing 24 bytes of stack arguments (offset 8),
with the body stack pointer at 40 and the six saved registers at 96 through 136. -/
namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.WhirLevels NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck

@[expose] public section

def slots : Slots := [(136, .rbp), (128, .r15), (120, .r14), (112, .r13), (104, .r12), (96, .rbx)]
def entryS : SState := init [160] [(.rsp, .ptr 0 144)]
def bodyS : SState := init [152] [(.rsp, .ptr 0 40)]
def retS : SState := init [152] [(.rsp, .ptr 0 8)]
def popS : SState := init [152] [(.rsp, .ptr 0 96)]
def lvS : SState := init [152, 24, 32] [(.rsp, .ptr 0 40), (.r14, .ptr 1 0), (.r13, .ptr 2 0)]
def wS : SState := init [152, 32] [(.rsp, .ptr 0 40), (.r13, .ptr 1 0)]
def nxS : SState := init [152, 48] [(.rsp, .ptr 0 40), (.r14, .ptr 1 0)]
def finS : SState := init [152, 24] [(.rsp, .ptr 0 40), (.r14, .ptr 1 0)]

def v48 : Sym :=
  .bin .sub .W64 (.ite (.cmp .ult .W64 (.reg .r9) (.lit 1)) (.reg .r9) (.lit 1)) (.reg .r9)
def v24 : Sym := .ite (.not (.cmp .ult .W64 (.reg .r9) (.lit 1))) (.bin .sub .W64 (.reg .r9) (.lit 1))
  (.lit 0)
def v12 : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .r9) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.reg .r9) (.lit 3)) (.lit 2))
def vMu : Sym := .bin .sub .W64 (.load 0 88 8) (.load 1 24 8)
def c1 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbp) (.reg .rbp)) (.lit 0)
def c3 : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
def c4 : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.load 0 80 8) (.reg .rbx)) (.lit 18446744073709551615)
def c6 : SBool := .not c3

def EntryOk (S : SState) : Prop :=
  ProOk 144 40 slots S = true ∧ (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    WordW 0 48 (.reg .rdi) S ∧ WordW 0 56 v24 S ∧ WordW 0 64 (.reg .rcx) S ∧
    WordW 0 72 (.reg .rdx) S ∧ WordW 0 80 v48 S ∧ WordW 0 88 (.reg .rsi) S ∧
    S.reg .r14 = some (.reg .r8) ∧ S.reg .rbp = some v12 ∧
    S.reg .rbx = some (.lit 18446744073709551615) ∧ S.reg .r13 = some (.load 0 152 8)
instance (S : SState) : Decidable (EntryOk S) := by unfold EntryOk; infer_instance

def Low (hi : Nat) (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ hi
instance (hi : Nat) (S : SState) : Decidable (Low hi S) := by unfold Low; infer_instance

def FoldOk (S : SState) : Prop :=
  MidOk 144 32 slots S = true ∧ Low 40 S ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .r14 = some (.ptr 1 0) ∧
    S.reg .r13 = some (.ptr 2 0) ∧ S.reg .r12 = some (.load 2 24 8) ∧
    S.reg .rdi = some (.load 0 48 8) ∧ S.reg .rsi = some (.load 1 0 8) ∧ S.reg .rdx = some (.ptr 2 0)
instance (S : SState) : Decidable (FoldOk S) := by unfold FoldOk; infer_instance

def MuOk (S : SState) : Prop :=
  MidOk 144 40 slots S = true ∧ S.mem = [] ∧ S.reg .rax = some vMu ∧
    S.reg .rbp = some (.reg .rbp) ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .r14 = some (.reg .r14) ∧ S.reg .r13 = some (.ptr 1 0) ∧ S.reg .r12 = some (.reg .r12)
instance (S : SState) : Decidable (MuOk S) := by unfold MuOk; infer_instance

def NextOk (S : SState) : Prop :=
  MidOk 144 0 slots S = true ∧ Low 32 S ∧ WordW 0 8 (.reg .r12) S ∧
    WordW 0 16 (.reg .rax) S ∧ WordW 0 24 (.reg .r13) S ∧ S.reg .r13 = some (.reg .r13) ∧
    S.reg .rdi = some (.load 0 48 8) ∧ S.reg .rsi = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    S.reg .rdx = some (.load 1 8 8) ∧ S.reg .rcx = some (.load 1 16 8) ∧
    S.reg .r8 = some (.load 1 24 8) ∧ S.reg .r9 = some (.load 1 32 8) ∧
    S.reg .rbp = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rbp)) ∧
    S.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧ S.reg .r15 = some (.ptr 1 24)
instance (S : SState) : Decidable (NextOk S) := by unfold NextOk; infer_instance

def BackOk (S : SState) : Prop :=
  MidOk 144 40 slots S = true ∧ S.mem = [] ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .r13 = some (.reg .r13) ∧ S.reg .r14 = some (.reg .r15)
instance (S : SState) : Decidable (BackOk S) := by unfold BackOk; infer_instance

def FinalOk (S : SState) : Prop :=
  MidOk 144 0 slots S = true ∧ Low 32 S ∧ WordW 0 8 (.load 0 72 8) S ∧
    WordW 0 16 (.load 0 64 8) S ∧ WordW 0 24 (.reg .r13) S ∧
    S.reg .rdi = some (.load 0 48 8) ∧ S.reg .rsi = some (.load 0 56 8) ∧
    S.reg .rdx = some (.load 1 8 8) ∧ S.reg .rcx = some (.load 1 16 8) ∧
    S.reg .r8 = some (.reg .r12) ∧ S.reg .r9 = some (.reg .rax)
instance (S : SState) : Decidable (FinalOk S) := by unfold FinalOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 lvS
sym_block run_b2 := exec b2 (after b1 lvS)
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 wS
sym_block run_b5 := exec b5 nxS
sym_block run_b6 := exec b6 retS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 finS
sym_block run_b9 := exec b9 retS
sym_block run_b10 := exec b10 popS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .fall) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : EntryOk (after b0 entryS) := by decide +kernel
public theorem exit_b1 : exec b1 lvS = some (after b1 lvS, .cond c1 label_6) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)
public theorem exit_b2 : exec b2 (after b1 lvS) = some (after b2 (after b1 lvS),
    .call NativeRustcVmX64.Vm.FoldRounds.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : FoldOk (after b2 (after b1 lvS)) := by decide +kernel
public theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS, .cond c3 label_6) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem ok_b3 : MidOk 144 40 slots (after b3 bodyS) = true ∧ (after b3 bodyS).mem = [] ∧
    (after b3 bodyS).regs = bodyS.regs := by decide +kernel
public theorem exit_b4 : exec b4 wS = some (after b4 wS, .cond c4 label_4) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem ok_b4 : MuOk (after b4 wS) := by decide +kernel
public theorem exit_b5 : exec b5 nxS = some (after b5 nxS, .call NativeRustcVmX64.Vm.NextLevel.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : NextOk (after b5 nxS) := by decide +kernel
public theorem exit_b6 : exec b6 retS = some (after b6 retS, .cond c6 label_1) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : BackOk (after b6 retS) := by decide +kernel
public theorem exit_b7 : exec b7 bodyS = some (after b7 bodyS, .jump label_7) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : MidOk 144 96 slots (after b7 bodyS) = true ∧ (after b7 bodyS).mem = [] ∧
    (after b7 bodyS).reg .rax = some (.lit 0) := by decide +kernel
public theorem exit_b8 : exec b8 finS = some (after b8 finS, .call NativeRustcVmX64.Vm.FinalLevel.entryLabel) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : FinalOk (after b8 finS) := by decide +kernel
public theorem exit_b9 : exec b9 retS = some (after b9 retS, .fall) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : MidOk 144 96 slots (after b9 retS) = true ∧ (after b9 retS).mem = [] ∧
    (after b9 retS).reg .rax = some (.reg .rax) := by decide +kernel
public theorem exit_b10 : exec b10 popS = some (after b10 popS, .ret (.load 0 144 8)) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : EpiOk 144 slots (after b10 popS) = true ∧ (after b10 popS).mem = [] ∧
    (after b10 popS).reg .rax = some (.reg .rax) := by decide +kernel

end NativeRustcVmX64.Whir.Levels.WL
