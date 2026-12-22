module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FirstClaim NativeRustcVmX64.Transcript

@[expose] public section

/-- The GOT slot supplying the indirect callee. -/
def gotS (l : Label) : SState :=
  (init [1336, 8] [(.rsp, .ptr 0 8)] [] [] [(.label (gotLabel l), 1, 0)]).withKnownBytes 1 0 8 (.label l)

def copyRetS : SState := init [1336, 16] [(.rsp, .ptr 0 8), (.r12, .label "memcpy")] [] [] argAliases

def commitS : SState := init [1336, 24] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]

def outS : SState := init [1336, 1152] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

def sizeTest : SBool := .cmp .ult .W64 (.load 0 72 8) (.lit 4)
def muTest : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)
def extendTest : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

def disjointWrite (S : SState) (p : Nat) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ w.off = p ∧ w.n = 8)
instance (S : SState) (p : Nat) : Decidable (disjointWrite S p) := by unfold disjointWrite; infer_instance

end

set_option Elab.async false

sym_block t21 := exec b21 (gotS "memset")
sym_block t22 := exec b22 callS
sym_block t23 := exec b23 callS
sym_block t24 := exec b24 callS
sym_block t25 := exec b25 (gotS "memset")
sym_block t26 := exec b26 callS
sym_block t27 := exec b27 callS
sym_block t28 := exec b28 callS
sym_block t29 := exec b29 callS
sym_block t30a := exec (b30.take 1) callS
sym_block t30b := exec ((b30.drop 1).take 3) commitS
sym_block t30c := exec (b30.drop 4) callS
sym_block t31 := exec b31 (gotS "memcpy")
sym_block t32 := exec b32 copyRetS
sym_block t33 := exec b33 outS
sym_block t35 := exec b35 callS

public section

theorem ok_b21 : MidOk 1328 0 slots (after b21 (gotS "memset")) = true ∧
    disjointWrite (after b21 (gotS "memset")) 160 ∧
    (after b21 (gotS "memset")).reg .r14 = some (.ptr 0 168) ∧
    (after b21 (gotS "memset")).reg .rdi = some (.ptr 0 168) ∧
    (after b21 (gotS "memset")).reg .rsi = some (.lit 0) ∧
    (after b21 (gotS "memset")).reg .rdx = some (.lit 384) := by rw [after_eq t21]; decide +kernel

theorem exit_b22 : exec b22 callS = some (after b22 callS, .cond sizeTest label_8) :=
  t22.trans (by rw [after_eq t22]; rfl)

theorem ok_b22 : MidOk 1328 8 slots (after b22 callS) = true ∧
    (after b22 callS).mem = [] ∧ atoms (after b22 callS) [.r14] = true := by rw [after_eq t22]; decide +kernel

theorem ok_b23 : MidOk 1328 0 slots (after b23 callS) = true ∧ within (after b23 callS) 0 8 = true ∧
    (after b23 callS).reg .rdi = some (.load 0 64 8) ∧
    (after b23 callS).reg .rsi = some (.lit 4) ∧
    (after b23 callS).reg .rdx = some (.reg .r14) ∧ (after b23 callS).reg .rcx = some (.lit 16) := by
  rw [after_eq t23]; decide +kernel

theorem ok_tests : ∀ b ∈ [b24, b27, b29], MidOk 1328 8 slots (after b callS) = true ∧
    (after b callS).mem = [] ∧ atoms (after b callS) [.rdx] = true := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [after_eq t24]; decide +kernel
  · rw [after_eq t27]; decide +kernel
  · rw [after_eq t29]; decide +kernel

theorem exit_b24 : exec b24 callS = some (after b24 callS, .cond muTest label_8) :=
  t24.trans (by rw [after_eq t24]; rfl)
theorem exit_b27 : exec b27 callS = some (after b27 callS, .cond extendTest label_8) :=
  t27.trans (by rw [after_eq t27]; rfl)
theorem exit_b29 : exec b29 callS = some (after b29 callS, .cond extendTest label_8) :=
  t29.trans (by rw [after_eq t29]; rfl)

theorem ok_b25 : MidOk 1328 0 slots (after b25 (gotS "memset")) = true ∧
    disjointWrite (after b25 (gotS "memset")) 160 ∧
    (∀ i < 8, findWrite 0 (160 + i) (after b25 (gotS "memset")).mem = some (.reg .rdx, i)) ∧
    (after b25 (gotS "memset")).reg .rbx = some (.bin .add .W64 (.lit 18446744073709551612) (.load 0 72 8)) ∧
    (after b25 (gotS "memset")).reg .r15 = some (.bin .add .W64 (.lit 96) (.load 0 64 8)) ∧
    (after b25 (gotS "memset")).reg .r14 = some (.ptr 0 552) ∧
    (after b25 (gotS "memset")).reg .rdi = some (.ptr 0 552) ∧
    (after b25 (gotS "memset")).reg .rsi = some (.lit 0) ∧
    (after b25 (gotS "memset")).reg .rdx = some (.lit 728) := by rw [after_eq t25]; decide +kernel

theorem ok_b26 : MidOk 1328 0 slots (after b26 callS) = true ∧ within (after b26 callS) 0 8 = true ∧
    (after b26 callS).reg .rdi = some (.reg .r14) ∧
    (after b26 callS).reg .rsi = some (.reg .r15) ∧ (after b26 callS).reg .rdx = some (.reg .rbx) := by
  rw [after_eq t26]; decide +kernel

theorem ok_b28 : MidOk 1328 0 slots (after b28 callS) = true ∧ within (after b28 callS) 0 8 = true ∧
    (after b28 callS).reg .rdi = some (.ptr 0 552) ∧ (after b28 callS).reg .rsi = some (.load 0 56 8) ∧
    (after b28 callS).reg .rdx = some (.lit 1) := by rw [after_eq t28]; decide +kernel

theorem ok_b30a : MidOk 1328 8 slots (after (b30.take 1) callS) = true ∧
    (after (b30.take 1) callS).mem = [] ∧ (after (b30.take 1) callS).reg .rax = some (.load 1 0 8) := by
  rw [after_eq t30a]; decide +kernel

theorem ok_b30b : MidOk 1328 8 slots (after ((b30.drop 1).take 3) commitS) = true ∧
    (after ((b30.drop 1).take 3) commitS).mem = [] ∧
    (after ((b30.drop 1).take 3) commitS).reg .rbx = some (.load 1 0 8) ∧
    (after ((b30.drop 1).take 3) commitS).reg .r14 = some (.load 1 8 8) ∧
    (after ((b30.drop 1).take 3) commitS).reg .r15 = some (.load 1 16 8) := by rw [after_eq t30b]; decide +kernel

theorem ok_b30c : MidOk 1328 0 slots (after (b30.drop 4) callS) = true ∧ within (after (b30.drop 4) callS) 0 8 = true ∧
    (after (b30.drop 4) callS).reg .rdi = some (.ptr 0 136) ∧
    (after (b30.drop 4) callS).reg .rsi = some (.load 0 56 8) ∧
    (after (b30.drop 4) callS).reg .rdx = some (.load 0 96 8) ∧
    atoms (after (b30.drop 4) callS) [.rbx, .r14, .r15] = true := by rw [after_eq t30c]; decide +kernel

@[expose] def xorLoad (r : Reg64) (o : Nat) : Sym := .bin .xor .W64 (.reg r) (.load 0 o 8)

theorem ok_b31 : MidOk 1328 0 slots (after b31 (gotS "memcpy")) = true ∧ within (after b31 (gotS "memcpy")) 0 8 = true ∧
    (after b31 (gotS "memcpy")).reg .rdi = some (.bin .add .W64 (.load 0 16 8) (.lit 32)) ∧
    (after b31 (gotS "memcpy")).reg .rsi = some (.ptr 0 160) ∧ (after b31 (gotS "memcpy")).reg .rdx = some (.lit 392) ∧
    (after b31 (gotS "memcpy")).reg .rbx = some (xorLoad .rbx 136) ∧
    (after b31 (gotS "memcpy")).reg .r14 = some (xorLoad .r14 144) ∧
    (after b31 (gotS "memcpy")).reg .r15 = some (xorLoad .r15 152) ∧
    (after b31 (gotS "memcpy")).reg .r13 = some (.load 0 16 8) ∧
    (after b31 (gotS "memcpy")).reg .r12 = some (.label "memcpy") := by rw [after_eq t31]; decide +kernel

theorem ok_b32 : MidOk 1328 0 slots (after b32 copyRetS) = true ∧ within (after b32 copyRetS) 0 8 = true ∧
    (after b32 copyRetS).reg .rdi = some (.bin .add .W64 (.reg .r13) (.lit 424)) ∧
    (after b32 copyRetS).reg .rsi = some (.ptr 0 552) ∧ (after b32 copyRetS).reg .rdx = some (.lit 728) ∧
    atoms (after b32 copyRetS) [.r13, .rbx, .r14, .r15] = true := by rw [after_eq t32]; decide +kernel

theorem ok_b33 : MidOk 1328 8 slots (after b33 outS) = true ∧ withinR (after b33 outS) 1 0 32 = true ∧
    (∀ t < 8, findWrite 1 (0 + t) (after b33 outS).mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b33 outS).mem = some (.reg .rbx, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b33 outS).mem = some (.reg .r14, t)) ∧
    (∀ t < 8, findWrite 1 (24 + t) (after b33 outS).mem = some (.reg .r15, t)) := by rw [after_eq t33]; decide +kernel

theorem ok_b35 : EpiOk 1328 slots (after b35 callS) = true ∧ (after b35 callS).mem = [] := by
  rw [after_eq t35]; decide +kernel

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
