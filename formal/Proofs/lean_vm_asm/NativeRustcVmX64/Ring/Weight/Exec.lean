module

import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.Ring.Psi.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RingWeight
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingWeight
public meta import NativeRustcVmX64.Transcript.Frame

/-! The 1104-byte `ring_weight` frame includes the call return slot. The powers start at
192, followed by the six register saves starting at 1056. -/
namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.RingWeight

@[expose] public section

abbrev slots : Slots := [(1096, .rbp), (1088, .r15), (1080, .r14), (1072, .r13), (1064, .r12), (1056, .rbx)]
abbrev powerOff (i : Nat) : Nat := 192 + 24 * i
abbrev ptr (n : Nat) : Sym := .ptr 0 (n : Int)
abbrev stk : SState := init [1112] [(.rsp, ptr 8)]
abbrev entry : SState := (init [1112, 8] [(.rsp, ptr 1104)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
  1 0 8 (.label "memset")

abbrev scale (x : Sym) : Sym := .bin .mul .W64 x (.lit 24)
abbrev ptrPlus (x : Reg64) (y : Reg64) : Sym := .bin .add .W64 (.reg x) (.reg y)
abbrev coefWin (r : Reg64) : SState := init [1112, 24] [(.rsp, ptr 8)] [] [] [(ptrPlus .r12 r, 1, 0)]
abbrev sumWin : SState := init [1112, 48] [(.rsp, ptr 8)] [] [] [(ptrPlus .r12 .rax, 1, 0)]
abbrev pairWin (i : Nat) : SState := init [1112, 48]
  [(.rsp, ptr 8), (.rsi, .lit (24 + 48 * i)), (.r15, .ptr 1 (-(48 * i : Nat) : Int))]
abbrev lastWin (i : Nat) : SState := init [1112, 24]
  [(.rsp, ptr 8), (.rcx, .lit i), (.r15, .ptr 1 (-(24 * i : Nat) : Int))]
abbrev mulWin (i : Nat) : SState := init [1112, 24]
  [(.rsp, ptr 8), (.r14, ptr (powerOff i)), (.r12, .ptr 1 0), (.rbp, ptr 8), (.rbx, ptr 88), (.r15, ptr 168)]
abbrev squareS (r a : Reg64) (i : Nat) : SState := init [1112]
  [(.rsp, ptr 8), (r, ptr (powerOff i)), (a, ptr 88)]
abbrev squareRetS (r : Reg64) (i : Nat) : SState := init [1112]
  [(.rsp, ptr 8), (r, ptr (powerOff i))]
abbrev exitS : SState := init [1112, 32] [(.rsp, ptr 8)] [] [] [(.load 0 128 8, 1, 0)]

abbrev mulLabel := NativeRustcVmX64.Vm.EWMul.entryLabel
abbrev sqLabel := NativeRustcVmX64.Vm.EWSquare.entryLabel
abbrev setLabel := NativeRustcVmX64.Vm.Memset.entryLabel

def Writes (s : SState) (p : Nat → Nat → Prop) : Prop := ∀ w ∈ s.mem, w.r = 0 ∧ p w.off w.n

def Stores (s : SState) (r o : Nat) (a b c : Sym) : Prop :=
  (∀ j < 8, findWrite r (o + j) s.mem = some (a, j)) ∧
  (∀ j < 8, findWrite r (o + 8 + j) s.mem = some (b, j)) ∧
  (∀ j < 8, findWrite r (o + 16 + j) s.mem = some (c, j))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entry
sym_block run_b1 := exec b1 stk
sym_block run_b2 := exec b2 stk
sym_block run_b3 := exec b3 stk
sym_block run_b4 := exec b4 stk
sym_block run_b5 := exec b5 sumWin
sym_block run_b6 := exec b6 stk
sym_block run_b7 := exec b7 stk
sym_block run_b8 := exec b8 (pairWin 0)
sym_block run_b9 := exec b9 stk
sym_block run_b10 := exec b10 (lastWin 0)
sym_block run_b11 := exec b11 stk
sym_block run_b12 := exec b12 stk
sym_block run_b13 := exec b13 (coefWin .rdi)
sym_block run_b14 := exec b14 (mulWin 0)
sym_block run_b15 := exec b15 stk
sym_block run_b16 := exec b16 stk
sym_block run_b17 := exec b17 (squareS .r13 .rbx 0)
sym_block run_b18 := exec b18 (squareRetS .r13 0)
sym_block run_b19 := exec b19 stk
sym_block run_b20 := exec b20 stk
sym_block run_b21 := exec b21 stk
sym_block run_b22 := exec b22 (coefWin .rbp)
sym_block run_b23 := exec b23 (squareS .r15 .rbx 0)
sym_block run_b24 := exec b24 (squareRetS .r15 0)
sym_block run_b25 := exec b25 stk
sym_block run_b26 := exec b26 exitS

end NativeRustcVmX64.Ring.Weight
