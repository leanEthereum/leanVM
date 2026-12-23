module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.TableWeights
public meta import Bridge.NativeRustcVmX64.Code.Vm.TableWeights
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableWeights NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays

@[expose] public section

/-- The prologue's frame includes the return slot for its callees, at offset zero. -/
abbrev F := 400
abbrev entryS : SState := frameS F
abbrev mS : SState := midS F

def slots : List (Nat × Reg64) :=
  [(392, .rbp), (384, .r15), (376, .r14), (368, .r13), (360, .r12), (352, .rbx)]

def L (o : Nat) : Sym := .load 0 o 8

def addS (u v : Sym) : Sym := .bin .add .W64 u v

def xorS (u v : Sym) : Sym := .bin .xor .W64 u v

def mulS (u v : Sym) : Sym := .bin .mul .W64 u v

/-- All six weights live in memory, directly in the contiguous source of the final copy. -/
def woff (j : Nat) := 208 + 24 * j

def hoff (j : Nat) := 144 - 8 * j

def htS : SState := init [408, 48] [(.rsp, .ptr 0 8)] [] [] [(.reg .rsi, 1, 0)]

def ptS : SState := init [408, 24] [(.rsp, .ptr 0 8)] [] []
  [(addS (.reg .r8) (.reg .rcx), 1, 0)]

def eqS : SState := init [408, 24] [(.rsp, .ptr 0 8)] [] []
  [(addS (L 96) (.reg .rcx), 1, 0)]

/-- The next block writes the previous result through the callee-saved pointer. -/
def postMulS (j : Nat) : SState := init [408] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 (woff j))] [] [] []

def copyS : SState :=
  (init [408, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

def WrW (S : SState) (o : Nat) (v : Sym) : Prop :=
  ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t)

instance (S : SState) (o : Nat) (v : Sym) : Decidable (WrW S o v) := by
  unfold WrW; infer_instance

def WrE (S : SState) (o : Nat) (a b c : Sym) : Prop :=
  WrW S o a ∧ WrW S (o + 8) b ∧ WrW S (o + 16) c

instance (S : SState) (o : Nat) (a b c : Sym) : Decidable (WrE S o a b c) := by
  unfold WrE; infer_instance

def InFrame (S : SState) (n : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n

instance (S : SState) (n : Nat) : Decidable (InFrame S n) := by
  unfold InFrame; infer_instance

def KeepW (S : SState) (os : List Nat) : Prop := ∀ o ∈ os, firstOverlap 0 o 8 S.mem = none

instance (S : SState) (os : List Nat) : Decidable (KeepW S os) := by
  unfold KeepW; infer_instance

def RegsAre (S : SState) (l : List (Reg64 × Sym)) : Prop := ∀ p ∈ l, S.reg p.1 = some p.2

instance (S : SState) (l : List (Reg64 × Sym)) : Decidable (RegsAre S l) := by
  unfold RegsAre; infer_instance

def kfo : List Nat := [88, 96, 168, 152, 144, 136, 128, 120, 112, 104, 160]

def weightsExcept (j : Nat) : List Nat :=
  ((List.range 6).filter (· ≠ j)).flatMap fun i ↦ [woff i, woff i + 8, woff i + 16]

def allWeights : List Nat := weightsExcept 6

def selected (j : Nat) (i a b : Sym) : Sym := .ite (.cmp .ult .W64 i (L (hoff j))) a b

/-- Every multiplication has the same output and factor scratch slots. -/
def MulArgs (j : Nat) (S : SState) : Prop :=
  RegsAre S [(.rsp, .ptr 0 0), (.rdi, .ptr 0 16), (.rsi, .ptr 0 (woff j)), (.rdx, .ptr 0 40)]

instance (j : Nat) (S : SState) : Decidable (MulArgs j S) := by
  unfold MulArgs; infer_instance

/-- The two alternatives at each call site, before its three conditional moves. -/
def tallSrc : Nat → Sym × Sym × Sym
  | 0 => (xorS (.reg .rbp) (.load 1 0 8), .reg .r14, .reg .rsi)
  | 1 => (.reg .rbp, .reg .r14, .reg .rbx)
  | 2 => (.reg .rbp, .reg .r14, L 184)
  | 3 => (.reg .rbp, L 176, .reg .r12)
  | _ => (.reg .rbp, .reg .r13, .reg .r12)

def shortSrc : Nat → Sym × Sym × Sym
  | 0 => (.load 1 0 8, .reg .r13, .reg .r9)
  | 1 | 2 => (.reg .r15, .reg .r13, .reg .r12)
  | 3 => (.reg .r15, .reg .r13, L 72)
  | 4 => (.reg .r14, .reg .r15, L 72)
  | _ => (L 192, .reg .r14, .reg .r15)

/-- Reading a factor limb after a block and the multiplication: a saved register, a newly
written local, or an untouched local. -/
def Rebind (S : SState) (dst src : Sym) : Prop :=
  match dst with
  | .reg r => calleeSaved r = true ∧ S.reg r = some src
  | .load 0 o 8 => 40 ≤ o ∧ o + 8 ≤ F + 8 ∧
      (WrW S o src ∨ (src = dst ∧ firstOverlap 0 o 8 S.mem = none))
  | _ => False

instance (S : SState) (dst src : Sym) : Decidable (Rebind S dst src) := by
  unfold Rebind
  split <;> infer_instance

def Rebind3 (S : SState) (dst src : Sym × Sym × Sym) : Prop :=
  Rebind S dst.1 src.1 ∧ Rebind S dst.2.1 src.2.1 ∧ Rebind S dst.2.2 src.2.2

instance (S : SState) (dst src : Sym × Sym × Sym) : Decidable (Rebind3 S dst src) := by
  unfold Rebind3; infer_instance

/-- Source locations of the same lanes after the register shuffle and spills. -/
def transport (j : Nat) : (Sym × Sym × Sym) × (Sym × Sym × Sym) :=
  match j with
  | 1 => (tallSrc 2, shortSrc 1)
  | 2 => ((.reg .rbp, L 176, L 184), shortSrc 3)
  | 3 => (tallSrc 3, shortSrc 3)
  | 4 => (tallSrc 4, (L 192, .reg .r15, L 72))
  | _ => (tallSrc j, shortSrc j)

def countSrc (j : Nat) : Sym := if j = 0 then .reg .r10 else L 64

def chosen (j : Nat) (a b : Sym) : Sym :=
  if j = 5 ∧ a = .reg .rbp ∧ b = L 192 then
    .ite (.not (.cmp .ult .W64 (countSrc j) (L (hoff j)))) b a
  else selected j (countSrc j) a b

def MulOk (j : Nat) (S : SState) : Prop :=
  let a := tallSrc j
  let b := shortSrc j
  let (ta, tb) := transport j
  MulArgs j S ∧ InFrame S 352 ∧
    WrE S 40 (chosen j a.1 b.1) (chosen j a.2.1 b.2.1) (chosen j a.2.2 b.2.2) ∧
    KeepW S (kfo ++ weightsExcept (if j = 0 then 6 else j - 1)) ∧
    (if j = 0 then
      WrW S 64 (.reg .r10) ∧ WrW S 80 (.reg .rcx) ∧ WrW S 200 (addS (.reg .r8) (.reg .rcx))
    else WrE S (woff (j - 1)) (L 16) (L 24) (L 32) ∧ KeepW S [64, 80, 200]) ∧
    (if j < 5 then Rebind3 S (tallSrc (j + 1)) ta ∧ Rebind3 S (shortSrc (j + 1)) tb
     else True) ∧
    (if j = 0 then True else S.reg .rbx = some (.ptr 0 (woff j)))

instance (j : Nat) (S : SState) : Decidable (MulOk j S) := by
  unfold MulOk
  dsimp only
  infer_instance

def mulBlock : Nat → List Directive
  | 0 => b3 | 1 => b4 | 2 => b5 | 3 => b6 | 4 => b7 | _ => b8

def mulOffset : Nat → Nat
  | 0 => b3Offset | 1 => b4Offset | 2 => b5Offset | 3 => b6Offset | 4 => b7Offset | _ => b8Offset

def mulStart : Nat → SState
  | 0 => ptS | 1 => mS | j + 2 => postMulS (j + 1)

def advanceOffset (j : Nat) : Nat := if j = 5 then b9Offset else mulOffset (j + 1)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 htS
sym_block run_b3 := exec b3 ptS
sym_block run_b4 := exec b4 mS
sym_block run_b5 := exec b5 (postMulS 1)
sym_block run_b6 := exec b6 (postMulS 2)
sym_block run_b7 := exec b7 (postMulS 3)
sym_block run_b8 := exec b8 (postMulS 4)
sym_block run_b9 := exec b9 (postMulS 5)
sym_block run_b10 := exec b10 ptS
sym_block run_b11 := exec b11 eqS
sym_block run_b12 := exec b12 copyS
sym_block run_b13 := exec b13 mS

public theorem slots_ok : ∀ p ∈ slots, 352 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
public theorem freeRegs_slots : freeRegs slots = [] := by native_decide

public theorem b0_ok : (∀ p ∈ slots, p.1 + 8 ≤ F ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    InFrame (after b0 entryS) F ∧ RegsAre (after b0 entryS)
      [(.rsp, .ptr 0 8), (.rsi, .reg .rsi), (.r8, .reg .r8), (.r9, .reg .r9)] ∧
    WrW (after b0 entryS) 88 (.reg .rdi) ∧ WrW (after b0 entryS) 96 (.reg .rdx) ∧
    WrW (after b0 entryS) 168 (.reg .rcx) ∧
    (∀ j < 6, WrE (after b0 entryS) (woff j) (.lit 1) (.lit 0) (.lit 0)) := by native_decide

public theorem b1_ok : RegsAre (after b1 htS) [(.rcx, .lit 0), (.r10, .lit 0),
      (.r8, .reg .r8), (.rsp, .ptr 0 8)] ∧ InFrame (after b1 htS) 352 ∧
    (∀ j < 6, WrW (after b1 htS) (hoff j) (.load 1 (8 * j) 8)) ∧
    WrW (after b1 htS) 152 (addS (.reg .r8)
      (mulS (addS (.reg .r9) (mulS (.reg .r9) (.lit 2))) (.lit 8))) ∧
    WrW (after b1 htS) 160 (.reg .r8) ∧ KeepW (after b1 htS) ([88, 96, 168] ++ allWeights) := by
  native_decide

public theorem mul_ok {j : Nat} (hj : j < 6) : MulOk j (after (mulBlock j) (mulStart j)) := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => native_decide

public theorem mul_run {j : Nat} (hj : j < 6) :
    exec (mulBlock j) (mulStart j) =
      some (after (mulBlock j) (mulStart j), .call NativeRustcVmX64.Vm.EWMul.entryLabel) := by
  match j, hj with
  | 0, _ => exact run_b3
  | 1, _ => exact run_b4
  | 2, _ => exact run_b5
  | 3, _ => exact run_b6
  | 4, _ => exact run_b7
  | 5, _ => exact run_b8

public theorem mul_advance {j : Nat} (hj : j < 6) :
    mulOffset j + (mulBlock j).length = advanceOffset j := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => native_decide

public theorem spill_init : Rebind (after (mulBlock 0) (mulStart 0)) (L 184) (.reg .rsi) := by
  native_decide

public theorem spill_mid :
    Rebind (after (mulBlock 1) (mulStart 1)) (L 176) (.reg .r14) ∧
    Rebind (after (mulBlock 1) (mulStart 1)) (L 72) (.reg .r12) := by native_decide

public theorem spill_low : Rebind (after (mulBlock 3) (mulStart 3)) (L 192) (.reg .r15) := by
  native_decide

public theorem b9_ok :
    RegsAre (after b9 (postMulS 5)) [(.rsp, .ptr 0 8), (.r8, L 160),
      (.r10, addS (L 64) (.lit 1)), (.rcx, addS (.lit 24) (L 80))] ∧
    InFrame (after b9 (postMulS 5)) 352 ∧
    WrE (after b9 (postMulS 5)) (woff 5) (L 16) (L 24) (L 32) ∧
    KeepW (after b9 (postMulS 5)) (kfo ++ weightsExcept 5) := by native_decide

public theorem b13_ok : restores slots F (after b13 mS) = true ∧ (after b13 mS).mem = [] := by
  native_decide

public theorem b0_run : exec b0 entryS = some (after b0 entryS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)) label_5) := run_b0

public theorem b1_run : exec b1 htS = some (after b1 htS, .jump label_2) := run_b1

public theorem b9_run : exec b9 (postMulS 5) = some (after b9 (postMulS 5),
    .cond (.cmp .eq .W64 (addS (.lit 24) (L 200)) (L 152)) label_5) := run_b9

public theorem b10_run : exec b10 ptS = some (after b10 ptS,
    .cond (.not (.cmp .ult .W64 (.reg .r10) (L 168))) label_4) := run_b10

public theorem b11_run : exec b11 eqS = some (after b11 eqS, .jump label_4) := run_b11

public theorem b12_run : exec b12 copyS = some (after b12 copyS, .call "memcpy") := run_b12

public theorem b13_run : exec b13 mS = some (after b13 mS, .ret (.load 0 F 8)) := run_b13

public theorem b1_keeps : keepsRegs htS (after b1 htS) (.rsp :: freeRegs slots) = true := by
  native_decide

public theorem b9_keeps : keepsRegs (postMulS 5) (after b9 (postMulS 5)) (.rsp :: freeRegs slots) = true := by
  native_decide

public theorem b10_keeps : keepsAll ptS (after b10 ptS) (freeRegs slots) = true ∧
    ∀ r ∈ [.r8, .rcx, .r10], (after b10 ptS).reg r = some (.reg r) := by native_decide

public theorem b11_keeps : keepsAll eqS (after b11 eqS) (freeRegs slots) = true ∧
    ∀ r ∈ [.r8, .rcx, .r10], (after b11 eqS).reg r = some (.reg r) := by native_decide

end NativeRustcVmX64.Tables.TableWeights
