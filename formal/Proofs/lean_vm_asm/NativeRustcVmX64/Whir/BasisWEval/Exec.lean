module

public import NativeRustcVmX64.Whir.BasisWEval.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval
public import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.LayoutWPlacement.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval
public meta import NativeRustcVmX64.Whir.BasisWEval.Frame

/-! Symbolic block certificates for the cubic `BasisW::eval` at the pinned x86-64 ABI. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BasisWEval NativeRustcVmX64.Transcript
open NativeRustcVm.Layout (columnCountW)

@[expose] public section

/-- Stack base includes the two pushed slice words and the nested return slot. -/
def slots : Slots := [(328, .rbp), (320, .r15), (312, .r14), (304, .r13), (296, .r12), (288, .rbx)]

def entryS : SState := init [344, 56] [(.rsp, .ptr 0 336), (.rsi, .ptr 1 0)]
def bodyS (o : Nat) : SState := init [344] [(.rsp, .ptr 0 (o : Int))]
def scaleS (r : Reg64) : SState := init [344, 24] [(.rsp, .ptr 0 24), (r, .ptr 1 0)]
def ringS : SState :=
  init [344, 56, 8] [(.rsp, .ptr 0 24), (.r13, .ptr 1 0)] [] [] [(.load 1 32 8, 2, 0)]
def claimsS : SState :=
  init [344, 56, 8] [(.rsp, .ptr 0 24), (.r13, .ptr 1 0)] [] [] [(.load 1 40 8, 2, 0)]
def colS : SState := init [344, 904] [(.rsp, .ptr 0 24), (.r14, .ptr 1 16)]
def col3 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))
def placeSym : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 col3 (.lit 8))
def placeS : SState := init [344, 24] [(.rsp, .ptr 0 24)] [] [] [(placeSym, 1, 0)]
def pentSym : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rax) (.lit 8))
def cwS : SState := init [344, 904, 24, 24] [(.rsp, .ptr 0 24), (.r14, .ptr 1 16)] [] []
  [(pentSym, 2, 0), (.load 0 72 8, 3, 0)]
def oodS : SState := init [344, 56, 8] [(.rsp, .ptr 0 24)] [] []
  [(.load 0 232 8, 1, 0), (.load 1 48 8, 2, 0)]
def outS : SState := init [344, 32] [(.rsp, .ptr 0 24)] [] [] [(.load 0 64 8, 1, 0)]

def c1 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)
def cTag : SBool := .not (.cmp .eq .W32 (.load 0 200 4) (.lit 1))
def r127 : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.lit 161))
  (.bin .mul .W64 (.load 2 0 8) (.lit 904)) (.lit 0)
def r147 : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.lit 161))
  (.bin .add .W64 (.lit 8) (.load 1 40 8)) (.reg .r14)
def c7 : SBool := .cmp .eq .W64 (.bin .and .W64 r127 r127) (.lit 0)
def r1210 : Sym := .bin .add .W64 (.lit 18446744073709550712) (.reg .r12)
def c10 : SBool := .cmp .eq .W64 r1210 (.lit 0)
def c11 : SBool := .not (.cmp .ult .W64 (.load 1 0 8) (.lit lit% columnCountW))
def c12 : SBool := .cmp .eq .W64 (.load 1 0 8) (.lit 0)
def cScale : SBool := .cmp .eq .W64 (.reg .rbp) (.reg .rcx)
def rcx4 : Sym := .ite (.not (.cmp .ult .W64 (.load 2 0 8) (.lit 37))) (.lit 8)
  (.bin .add .W64 (.lit 8) (.load 1 32 8))
def r84 : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.lit 37)) (.load 2 0 8) (.lit 0)
def rcx16 : Sym := .ite (.cmp .ult .W64 (.load 1 8 8) (.lit 37)) (.ptr 1 16) (.lit 8)
def r816 : Sym := .ite (.not (.cmp .ult .W64 (.load 1 8 8) (.lit 37))) (.lit 0) (.load 1 8 8)
def rsi25 : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.lit 33))
  (.bin .add .W64 (.lit 8) (.load 1 48 8)) (.lit 8)
def rdx25 : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.lit 33)) (.load 2 0 8) (.lit 0)

def scaleEndS : Sym := .bin .add .W64 (.reg .rbx)
  (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8))
def sum0 : Sym := .bin .xor .W64 (.load 0 56 8) (.load 0 104 8)
def sum1 : Sym := .bin .xor .W64 (.reg .r15) (.load 0 112 8)
def sum2 : Sym := .bin .xor .W64 (.reg .r13) (.load 0 120 8)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (bodyS 24)
sym_block run_b2 := exec b2 (scaleS .rbx)
sym_block run_b3 := exec b3 (bodyS 24)
sym_block run_b4 := exec b4 ringS
sym_block run_b5 := exec b5 (bodyS 8)
sym_block run_b6 := exec b6 (bodyS 24)
sym_block run_b7 := exec b7 claimsS
sym_block run_b8 := exec b8 (bodyS 24)
sym_block run_b10 := exec b10 (bodyS 24)
sym_block run_b11 := exec b11 colS
sym_block run_b12 := exec b12 placeS
sym_block run_b13 := exec b13 (bodyS 24)
sym_block run_b14 := exec b14 (scaleS .rbp)
sym_block run_b15 := exec b15 (bodyS 24)
sym_block run_b16 := exec b16 cwS
sym_block run_b17 := exec b17 (bodyS 8)
sym_block run_b18 := exec b18 (bodyS 24)
sym_block run_b19 := exec b19 (bodyS 24)
sym_block run_b21 := exec b21 (bodyS 24)
sym_block run_b22 := exec b22 (bodyS 24)
sym_block run_b23 := exec b23 (scaleS .rbp)
sym_block run_b24 := exec b24 (bodyS 24)
sym_block run_b25 := exec b25 oodS
sym_block run_b26 := exec b26 (bodyS 24)
sym_block run_b27 := exec b27 outS
sym_block run_b28 := exec b28 (bodyS 24)

public section

theorem exit_b0 : exec b0 entryS = some ((after b0 entryS), .call NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

theorem exit_b1 : exec b1 (bodyS 24) = some ((after b1 (bodyS 24)), .cond c1 label_2) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)

theorem exit_b2 : exec b2 (scaleS .rbx) = some ((after b2 (scaleS .rbx)), .jump label_3) :=
  run_b2.trans (by rw [after_eq run_b2])

theorem exit_b3 : exec b3 (bodyS 24) = some ((after b3 (bodyS 24)), .fall) :=
  run_b3.trans (by rw [after_eq run_b3])

theorem exit_b4 : exec b4 ringS = some ((after b4 ringS), .call NativeRustcVmX64.Vm.RingClaimWeight.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])

theorem exit_b5 : exec b5 (bodyS 8) = some ((after b5 (bodyS 8)), .cond cTag label_6) :=
  run_b5.trans (by rw [after_eq run_b5]; rfl)

theorem exit_b6 : exec b6 (bodyS 24) = some ((after b6 (bodyS 24)), .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b6.trans (by rw [after_eq run_b6])

theorem exit_b7 : exec b7 claimsS = some ((after b7 claimsS), .cond c7 label_5) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)

theorem exit_b8 : exec b8 (bodyS 24) = some ((after b8 (bodyS 24)), .jump label_8) :=
  run_b8.trans (by rw [after_eq run_b8])

theorem exit_b10 : exec b10 (bodyS 24) = some ((after b10 (bodyS 24)), .cond c10 label_13) :=
  run_b10.trans (by rw [after_eq run_b10]; rfl)

theorem exit_b11 : exec b11 colS = some ((after b11 colS), .cond c11 label_12) :=
  run_b11.trans (by rw [after_eq run_b11]; rfl)

theorem exit_b12 : exec b12 placeS = some ((after b12 placeS), .cond c12 label_12) :=
  run_b12.trans (by rw [after_eq run_b12]; rfl)

theorem exit_b13 : exec b13 (bodyS 24) = some ((after b13 (bodyS 24)), .cond cScale label_15) :=
  run_b13.trans (by rw [after_eq run_b13]; rfl)

theorem exit_b14 : exec b14 (scaleS .rbp) = some ((after b14 (scaleS .rbp)), .jump label_16) :=
  run_b14.trans (by rw [after_eq run_b14])

theorem exit_b15 : exec b15 (bodyS 24) = some ((after b15 (bodyS 24)), .fall) :=
  run_b15.trans (by rw [after_eq run_b15])

theorem exit_b16 : exec b16 cwS = some ((after b16 cwS), .call NativeRustcVmX64.Vm.ColumnWeight.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])

theorem exit_b17 : exec b17 (bodyS 8) = some ((after b17 (bodyS 8)), .cond cTag label_18) :=
  run_b17.trans (by rw [after_eq run_b17]; rfl)

theorem exit_b18 : exec b18 (bodyS 24) = some ((after b18 (bodyS 24)), .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b18.trans (by rw [after_eq run_b18])

theorem exit_b19 : exec b19 (bodyS 24) = some ((after b19 (bodyS 24)), .jump label_12) :=
  run_b19.trans (by rw [after_eq run_b19])

theorem exit_b21 : exec b21 (bodyS 24) = some ((after b21 (bodyS 24)), .fall) :=
  run_b21.trans (by rw [after_eq run_b21])

theorem exit_b22 : exec b22 (bodyS 24) = some ((after b22 (bodyS 24)), .cond cScale label_20) :=
  run_b22.trans (by rw [after_eq run_b22]; rfl)

theorem exit_b23 : exec b23 (scaleS .rbp) = some ((after b23 (scaleS .rbp)), .jump label_21) :=
  run_b23.trans (by rw [after_eq run_b23])

theorem exit_b24 : exec b24 (bodyS 24) = some ((after b24 (bodyS 24)), .fall) :=
  run_b24.trans (by rw [after_eq run_b24])

theorem exit_b25 : exec b25 oodS = some ((after b25 oodS), .call NativeRustcVmX64.Vm.EqEval.entryLabel) :=
  run_b25.trans (by rw [after_eq run_b25])

theorem exit_b26 : exec b26 (bodyS 24) = some ((after b26 (bodyS 24)), .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  run_b26.trans (by rw [after_eq run_b26])

theorem exit_b27 : exec b27 outS = some ((after b27 outS), .fall) :=
  run_b27.trans (by rw [after_eq run_b27])

theorem exit_b28 : exec b28 (bodyS 24) = some ((after b28 (bodyS 24)), .ret (.load 0 336 8)) :=
  run_b28.trans (by rw [after_eq run_b28])

theorem ok_b0 : ProOk 336 16 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 336) ∧
    (after b0 entryS).reg .r13 = some (.ptr 1 0) ∧
    (after b0 entryS).reg .r12 = some (.reg .rdi) ∧
    (after b0 entryS).reg .rbx = some (.load 1 0 8) ∧
    (after b0 entryS).reg .r15 = some (.load 1 8 8) ∧
    (after b0 entryS).reg .rdi = some (.load 1 16 8) ∧
    wrote (after b0 entryS) 0 40 (.reg .rdx) = true ∧
    wrote (after b0 entryS) 0 48 (.reg .rcx) = true ∧
    wrote (after b0 entryS) 0 72 (.load 1 16 8) = true := by
  rw [after_eq run_b0]; decide +kernel

theorem ok_b1 : MidOk 336 24 slots (after b1 (bodyS 24)) = true ∧
    (after b1 (bodyS 24)).mem = [] ∧
    Keeps (after b1 (bodyS 24)) [.rax, .rdx, .rbx, .r12, .r13, .r15] = true := by
  rw [after_eq run_b1]; decide +kernel

theorem ok_b2 : MidOk 336 24 slots (after b2 (scaleS .rbx)) = true ∧
    (∀ w ∈ (after b2 (scaleS .rbx)).mem, w.r = 0 ∧ w.off + w.n ≤ 152) ∧
    missWs [40, 48, 64, 72] (after b2 (scaleS .rbx)) = true ∧
    (after b2 (scaleS .rbx)).reg .rbx = some (.ptr 1 0) ∧
    (after b2 (scaleS .rbx)).reg .rbp = some (.ptr 1 24) ∧
    Keeps (after b2 (scaleS .rbx)) [.rax, .rdx, .r12, .r13, .r15] = true ∧
    wrote (after b2 (scaleS .rbx)) 0 128 (.load 1 0 8) = true ∧
    wrote (after b2 (scaleS .rbx)) 0 136 (.load 1 8 8) = true ∧
    wrote (after b2 (scaleS .rbx)) 0 144 (.load 1 16 8) = true := by
  rw [after_eq run_b2]; decide +kernel

theorem ok_b3 : MidOk 336 24 slots (after b3 (bodyS 24)) = true ∧
    (∀ w ∈ (after b3 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 152) ∧
    missWs [40, 48, 64, 72] (after b3 (bodyS 24)) = true ∧
    (after b3 (bodyS 24)).reg .rbp = some (.reg .rbx) ∧
    Keeps (after b3 (bodyS 24)) [.rax, .rdx, .rbx, .r12, .r13, .r15] = true ∧
    wrote (after b3 (bodyS 24)) 0 128 (.lit 0) = true ∧
    wrote (after b3 (bodyS 24)) 0 136 (.lit 0) = true ∧
    wrote (after b3 (bodyS 24)) 0 144 (.lit 0) = true := by
  rw [after_eq run_b3]; decide +kernel

theorem ok_b4 : MidOk 336 0 slots (after b4 ringS) = true ∧
    (∀ w ∈ (after b4 ringS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    missWs [40, 48, 72, 128, 136, 144] (after b4 ringS) = true ∧
    (after b4 ringS).reg .r13 = some (.ptr 1 0) ∧
    (after b4 ringS).reg .rdi = some (.ptr 0 200) ∧
    (after b4 ringS).reg .rdx = some (.reg .rdx) ∧
    (after b4 ringS).reg .rsi = some (.reg .rax) ∧
    (after b4 ringS).reg .rcx = some (rcx4) ∧
    (after b4 ringS).reg .r8 = some (r84) ∧
    (after b4 ringS).reg .r9 = some (.bin .add .W64 (.lit 24) (.load 1 24 8)) ∧
    Keeps (after b4 ringS) [.rbx, .rbp, .r12, .r15] = true ∧
    wrote (after b4 ringS) 0 8 (.load 0 40 8) = true ∧
    wrote (after b4 ringS) 0 16 (.load 0 48 8) = true := by
  rw [after_eq run_b4]; decide +kernel

theorem ok_b5 : MidOk 336 24 slots (after b5 (bodyS 8)) = true ∧
    (after b5 (bodyS 8)).mem = [] ∧
    Keeps (after b5 (bodyS 8)) [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  rw [after_eq run_b5]; decide +kernel

theorem ok_b17 : MidOk 336 24 slots (after b17 (bodyS 8)) = true ∧
    (after b17 (bodyS 8)).mem = [] ∧
    Keeps (after b17 (bodyS 8)) [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  rw [after_eq run_b17]; decide +kernel

theorem ok_b6 : MidOk 336 16 slots (after b6 (bodyS 24)) = true ∧
    (∀ w ∈ (after b6 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 264) ∧
    missWs [40, 48, 72, 128, 136, 144] (after b6 (bodyS 24)) = true ∧
    (after b6 (bodyS 24)).reg .rdi = some (.ptr 0 80) ∧
    (after b6 (bodyS 24)).reg .rsi = some (.ptr 0 128) ∧
    (after b6 (bodyS 24)).reg .rdx = some (.ptr 0 240) ∧
    wrote (after b6 (bodyS 24)) 0 64 (.reg .r12) = true ∧
    wrote (after b6 (bodyS 24)) 0 32 (scaleEndS) = true ∧
    wrote (after b6 (bodyS 24)) 0 240 (.load 0 208 8) = true ∧
    wrote (after b6 (bodyS 24)) 0 248 (.load 0 216 8) = true ∧
    wrote (after b6 (bodyS 24)) 0 256 (.load 0 224 8) = true ∧
    Keeps (after b6 (bodyS 24)) [.rbp, .r13] = true := by
  rw [after_eq run_b6]; decide +kernel

theorem ok_b7 : MidOk 336 24 slots (after b7 claimsS) = true ∧
    (∀ w ∈ (after b7 claimsS).mem, w.r = 0 ∧ w.off + w.n ≤ 240) ∧
    missWs [40, 48, 64, 72, 32, 80, 88, 96] (after b7 claimsS) = true ∧
    (after b7 claimsS).reg .r12 = some (r127) ∧
    (after b7 claimsS).reg .r14 = some (r147) ∧
    (after b7 claimsS).reg .r13 = some (.ptr 1 0) ∧
    Keeps (after b7 claimsS) [.rbp] = true ∧
    wrote (after b7 claimsS) 0 56 (.load 0 80 8) = true ∧
    wrote (after b7 claimsS) 0 232 (.ptr 1 0) = true := by
  rw [after_eq run_b7]; decide +kernel

theorem ok_b8 : MidOk 336 24 slots (after b8 (bodyS 24)) = true ∧
    (after b8 (bodyS 24)).mem = [] ∧
    Keeps (after b8 (bodyS 24)) [.rbp, .r12] = true ∧
    (after b8 (bodyS 24)).reg .r14 = some (.bin .add .W64 (.lit 16) (.reg .r14)) ∧
    (after b8 (bodyS 24)).reg .rsi = some (.bin .add .W64 (.load 0 72 8) (.lit 128)) ∧
    (after b8 (bodyS 24)).reg .r15 = some (.load 0 88 8) ∧
    (after b8 (bodyS 24)).reg .r13 = some (.load 0 96 8) ∧
    (after b8 (bodyS 24)).reg .rcx = some (.load 0 32 8) := by
  rw [after_eq run_b8]; decide +kernel

theorem ok_b10 : MidOk 336 24 slots (after b10 (bodyS 24)) = true ∧
    (after b10 (bodyS 24)).mem = [] ∧
    Keeps (after b10 (bodyS 24)) [.r15, .r13, .rbp, .rsi, .rcx] = true ∧
    (after b10 (bodyS 24)).reg .r12 = some (r1210) ∧
    (after b10 (bodyS 24)).reg .r14 = some (.bin .add .W64 (.lit 904) (.reg .r14)) := by
  rw [after_eq run_b10]; decide +kernel

theorem ok_b11 : MidOk 336 24 slots (after b11 colS) = true ∧
    (after b11 colS).mem = [] ∧
    Keeps (after b11 colS) [.r12, .r15, .r13, .rbp, .rsi, .rcx] = true ∧
    (after b11 colS).reg .r14 = some (.ptr 1 16) ∧
    (after b11 colS).reg .rax = some (.load 1 0 8) := by
  rw [after_eq run_b11]; decide +kernel

theorem ok_b12 : MidOk 336 24 slots (after b12 placeS) = true ∧
    (after b12 placeS).mem = [] ∧
    Keeps (after b12 placeS) [.r12, .r14, .r15, .r13, .rbp, .rsi, .rcx] = true ∧
    (after b12 placeS).reg .rax = some (col3) := by
  rw [after_eq run_b12]; decide +kernel

theorem ok_b13 : MidOk 336 24 slots (after b13 (bodyS 24)) = true ∧
    (after b13 (bodyS 24)).mem = [] ∧
    Keeps (after b13 (bodyS 24)) [.r12, .r14, .r15, .r13, .rbp, .rsi, .rcx, .rax] = true := by
  rw [after_eq run_b13]; decide +kernel

theorem ok_b22 : MidOk 336 24 slots (after b22 (bodyS 24)) = true ∧
    (after b22 (bodyS 24)).mem = [] ∧
    Keeps (after b22 (bodyS 24)) [.r12, .r14, .r15, .r13, .rbp, .rsi, .rcx] = true := by
  rw [after_eq run_b22]; decide +kernel

theorem ok_b14 : MidOk 336 24 slots (after b14 (scaleS .rbp)) = true ∧
    (∀ w ∈ (after b14 (scaleS .rbp)).mem, w.r = 0 ∧ w.off + w.n ≤ 200) ∧
    missWs [40, 48, 64, 72, 32, 56, 232] (after b14 (scaleS .rbp)) = true ∧
    Keeps (after b14 (scaleS .rbp)) [.r12, .r14, .r15, .r13, .rsi, .rax] = true ∧
    (after b14 (scaleS .rbp)).reg .rbp = some (.ptr 1 24) ∧
    wrote (after b14 (scaleS .rbp)) 0 176 (.load 1 0 8) = true ∧
    wrote (after b14 (scaleS .rbp)) 0 184 (.load 1 8 8) = true ∧
    wrote (after b14 (scaleS .rbp)) 0 192 (.load 1 16 8) = true := by
  rw [after_eq run_b14]; decide +kernel

theorem ok_b15 : MidOk 336 24 slots (after b15 (bodyS 24)) = true ∧
    (∀ w ∈ (after b15 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 200) ∧
    missWs [40, 48, 64, 72, 32, 56, 232] (after b15 (bodyS 24)) = true ∧
    Keeps (after b15 (bodyS 24)) [.r12, .r14, .r15, .r13, .rsi, .rax] = true ∧
    (after b15 (bodyS 24)).reg .rbp = some (.reg .rcx) ∧
    wrote (after b15 (bodyS 24)) 0 176 (.lit 0) = true ∧
    wrote (after b15 (bodyS 24)) 0 184 (.lit 0) = true ∧
    wrote (after b15 (bodyS 24)) 0 192 (.lit 0) = true := by
  rw [after_eq run_b15]; decide +kernel

theorem ok_b23 : MidOk 336 24 slots (after b23 (scaleS .rbp)) = true ∧
    (∀ w ∈ (after b23 (scaleS .rbp)).mem, w.r = 0 ∧ w.off + w.n ≤ 176) ∧
    missWs [40, 48, 64, 72, 32, 56, 232] (after b23 (scaleS .rbp)) = true ∧
    Keeps (after b23 (scaleS .rbp)) [.r15, .r13] = true ∧
    wrote (after b23 (scaleS .rbp)) 0 152 (.load 1 0 8) = true ∧
    wrote (after b23 (scaleS .rbp)) 0 160 (.load 1 8 8) = true ∧
    wrote (after b23 (scaleS .rbp)) 0 168 (.load 1 16 8) = true := by
  rw [after_eq run_b23]; decide +kernel

theorem ok_b24 : MidOk 336 24 slots (after b24 (bodyS 24)) = true ∧
    (∀ w ∈ (after b24 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 176) ∧
    missWs [40, 48, 64, 72, 32, 56, 232] (after b24 (bodyS 24)) = true ∧
    Keeps (after b24 (bodyS 24)) [.r15, .r13] = true ∧
    wrote (after b24 (bodyS 24)) 0 152 (.lit 0) = true ∧
    wrote (after b24 (bodyS 24)) 0 160 (.lit 0) = true ∧
    wrote (after b24 (bodyS 24)) 0 168 (.lit 0) = true := by
  rw [after_eq run_b24]; decide +kernel

theorem ok_b16 : MidOk 336 0 slots (after b16 cwS) = true ∧
    (∀ w ∈ (after b16 cwS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    missWs [40, 48, 64, 72, 32, 56, 232, 176, 184, 192] (after b16 cwS) = true ∧
    Keeps (after b16 cwS) [.rbp, .r12, .r13, .r15] = true ∧
    (after b16 cwS).reg .r14 = some (.ptr 1 16) ∧
    (after b16 cwS).reg .rbx = some (.reg .rsi) ∧
    (after b16 cwS).reg .rdi = some (.ptr 0 200) ∧
    (after b16 cwS).reg .rsi = some (.load 2 8 8) ∧
    (after b16 cwS).reg .rdx = some (.load 2 16 8) ∧
    (after b16 cwS).reg .rcx = some (rcx16) ∧
    (after b16 cwS).reg .r8 = some (r816) ∧
    (after b16 cwS).reg .r9 = some (.load 3 16 8) ∧
    wrote (after b16 cwS) 0 8 (.load 0 40 8) = true ∧
    wrote (after b16 cwS) 0 16 (.load 0 48 8) = true := by
  rw [after_eq run_b16]; decide +kernel

theorem ok_b18 : MidOk 336 16 slots (after b18 (bodyS 24)) = true ∧
    (∀ w ∈ (after b18 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 288) ∧
    missWs [40, 48, 64, 72, 32, 56, 232] (after b18 (bodyS 24)) = true ∧
    Keeps (after b18 (bodyS 24)) [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧
    (after b18 (bodyS 24)).reg .rdi = some (.ptr 0 104) ∧
    (after b18 (bodyS 24)).reg .rsi = some (.ptr 0 176) ∧
    (after b18 (bodyS 24)).reg .rdx = some (.ptr 0 264) ∧
    wrote (after b18 (bodyS 24)) 0 264 (.load 0 208 8) = true ∧
    wrote (after b18 (bodyS 24)) 0 272 (.load 0 216 8) = true ∧
    wrote (after b18 (bodyS 24)) 0 280 (.load 0 224 8) = true := by
  rw [after_eq run_b18]; decide +kernel

theorem ok_b19 : MidOk 336 24 slots (after b19 (bodyS 24)) = true ∧
    (∀ w ∈ (after b19 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 104) ∧
    missWs [40, 48, 64, 72, 32, 232] (after b19 (bodyS 24)) = true ∧
    Keeps (after b19 (bodyS 24)) [.rbp, .r12, .r14] = true ∧
    (after b19 (bodyS 24)).reg .rsi = some (.reg .rbx) ∧
    (after b19 (bodyS 24)).reg .rcx = some (.load 0 32 8) ∧
    (after b19 (bodyS 24)).reg .r15 = some (sum1) ∧
    (after b19 (bodyS 24)).reg .r13 = some (sum2) ∧
    wrote (after b19 (bodyS 24)) 0 56 (sum0) = true := by
  rw [after_eq run_b19]; decide +kernel

theorem ok_b21 : MidOk 336 24 slots (after b21 (bodyS 24)) = true ∧
    (after b21 (bodyS 24)).mem = [] ∧
    Keeps (after b21 (bodyS 24)) [.rbp] = true ∧
    (after b21 (bodyS 24)).reg .r15 = some (.load 0 88 8) ∧
    (after b21 (bodyS 24)).reg .r13 = some (.load 0 96 8) ∧
    (after b21 (bodyS 24)).reg .rcx = some (.load 0 32 8) := by
  rw [after_eq run_b21]; decide +kernel

theorem ok_b25 : MidOk 336 16 slots (after b25 oodS) = true ∧
    (∀ w ∈ (after b25 oodS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    missWs [40, 48, 64, 72, 32, 56, 232, 152, 160, 168] (after b25 oodS) = true ∧
    Keeps (after b25 oodS) [.r13, .r15] = true ∧
    (after b25 oodS).reg .r12 = some (.ptr 0 200) ∧
    (after b25 oodS).reg .rdi = some (.ptr 0 200) ∧
    (after b25 oodS).reg .rsi = some (rsi25) ∧
    (after b25 oodS).reg .rdx = some (rdx25) ∧
    (after b25 oodS).reg .rcx = some (.load 0 40 8) ∧
    (after b25 oodS).reg .r8 = some (.load 0 48 8) := by
  rw [after_eq run_b25]; decide +kernel

theorem ok_b26 : MidOk 336 16 slots (after b26 (bodyS 24)) = true ∧
    (∀ w ∈ (after b26 (bodyS 24)).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    Keeps (after b26 (bodyS 24)) [.r13, .r15] = true ∧
    (after b26 (bodyS 24)).reg .rdi = some (.ptr 0 104) ∧
    (after b26 (bodyS 24)).reg .rsi = some (.ptr 0 152) ∧
    (after b26 (bodyS 24)).reg .rdx = some (.reg .r12) := by
  rw [after_eq run_b26]; decide +kernel

theorem ok_b27 : (∀ w ∈ (after b27 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    (after b27 outS).reg .rsp = some (.ptr 0 24) ∧
    wrote (after b27 outS) 1 0 (.lit 1) = true ∧
    wrote (after b27 outS) 1 8 (sum0) = true ∧
    wrote (after b27 outS) 1 16 (sum1) = true ∧
    wrote (after b27 outS) 1 24 (sum2) = true := by
  rw [after_eq run_b27]; decide +kernel

theorem ok_b28 : EpiOk 336 slots (after b28 (bodyS 24)) = true ∧
    (after b28 (bodyS 24)).mem = [] := by
  rw [after_eq run_b28]; decide +kernel

end

end NativeRustcVmX64.Whir.BasisWEval
