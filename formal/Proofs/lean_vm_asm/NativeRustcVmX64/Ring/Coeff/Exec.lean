module

import Mathlib.Tactic.FinCases
public import NativeRustcVmX64.Ring.Psi.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.RingCoefficients
public import NativeRustcVmX64.Got
public meta import Bridge.NativeRustcVmX64.Code.Vm.RingCoefficients
public meta import Elf.X64.Sym.Tactic
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.RingCoefficients

@[expose] public section

abbrev slots : Slots := [(296, .rbp), (288, .r15), (280, .r14), (272, .r13), (264, .r12), (256, .rbx)]
abbrev gOff (j : Nat) := 64 + 24 * j
abbrev rowKey : Sym := mkAdd64 (.reg .rbx) (mkBin .mul .W64 (.reg .r12) (.lit 8))
abbrev fKey : Sym := mkAdd64 (.load 0 56 8) (.reg .r12)
abbrev entry : SState := (init [312, 8] [(.rsp, .ptr 0 304)] [] []
  [(.gotSlot "memcpy", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")
abbrev plain : SState := init [312] [(.rsp, .ptr 0 8)]
abbrev firstMul : SState := init [312] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8)]
abbrev products : SState := init [312, 192] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8)] [] [] [(rowKey, 1, 0)]
abbrev firstFrob := products
abbrev frob (j : Nat) : SState := init [312] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8),
  (.r14, .ptr 0 32), (.r13, .ptr 0 88), (.r15, .ptr 0 (Int.ofNat (gOff (max 2 (j - 1)))))]
abbrev last : SState := init [312] [(.rsp, .ptr 0 8), (.r15, .ptr 0 232)]

abbrev prodB (j : Fin 7) : List Directive := #[b3, b4, b5, b6, b7, b8, b9][j]
abbrev prodOff (j : Fin 7) : Nat := #[b3Offset, b4Offset, b5Offset, b6Offset, b7Offset, b8Offset, b9Offset][j]
abbrev prodNext (j : Fin 7) : Nat := #[b4Offset, b5Offset, b6Offset, b7Offset, b8Offset, b9Offset, b10Offset][j]
abbrev frobB (j : Fin 7) : List Directive := #[b11, b12, b13, b14, b15, b16, b17][j]
abbrev frobOff (j : Fin 7) : Nat := #[b11Offset, b12Offset, b13Offset, b14Offset, b15Offset, b16Offset, b17Offset][j]
abbrev frobNext (j : Fin 7) : Nat := #[b12Offset, b13Offset, b14Offset, b15Offset, b16Offset, b17Offset, b18Offset][j]

def Copy24 (S : SState) (r o i : Nat) : Prop :=
  (∀ a < 8, findWrite r (o + a) S.mem = some (.load 0 i 8, a)) ∧
  (∀ a < 8, findWrite r (o + 8 + a) S.mem = some (.load 0 (i + 8) 8, a)) ∧
  (∀ a < 8, findWrite r (o + 16 + a) S.mem = some (.load 0 (i + 16) 8, a))

def Within (w : Write) (r o n : Nat) : Prop := w.r = r ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n

structure ProductCert (j : Fin 7) where
  state : SState
  place : (prodB j).IsInfixAt code (prodOff j)
  nonempty : prodB j ≠ []
  next : prodOff j + (prodB j).length = prodNext j
  run : exec (prodB j) products = some (state, .call NativeRustcVmX64.Vm.EWMul.entryLabel)
  frame : MidOk 304 0 slots state = true
  writes : ∀ w ∈ state.mem, Within w 0 0 8 ∨ Within w 1 (24 * j.val) 24
  copy : Copy24 state 1 (24 * j.val) 8
  di : state.reg .rdi = some (.ptr 0 8)
  si : state.reg .rsi = some (.reg .r14)
  dx : state.reg .rdx = some (.ptr 0 (Int.ofNat (gOff (j.val + 1))))
  rbx : state.reg .rbx = some (.reg .rbx)
  r12 : state.reg .r12 = some (.reg .r12)
  rbp : state.reg .rbp = some (.ptr 0 8)
  r14 : state.reg .r14 = some (.reg .r14)
  r13 : state.reg .r13 = some (if j.val == 0 then .ptr 0 88 else .reg .r13)
  r15 : state.reg .r15 = some (if j.val == 1 then .ptr 0 112 else .reg .r15)

structure FrobCert (j : Fin 7) where
  state : SState
  place : (frobB j).IsInfixAt code (frobOff j)
  nonempty : frobB j ≠ []
  next : frobOff j + (frobB j).length = frobNext j
  run : exec (frobB j) (frob (j.val + 1)) = some (state, .call NativeRustcVmX64.Vm.EWSqIter.entryLabel)
  frame : MidOk 304 0 slots state = true
  writes : ∀ w ∈ state.mem, Within w 0 0 32 ∨ Within w 0 (gOff j) 24
  update : Copy24 state 0 (gOff j) 32
  copy : Copy24 state 0 8 (gOff (j.val + 1))
  di : state.reg .rdi = some (.ptr 0 32)
  si : state.reg .rsi = some (.lit 8)
  dx : state.reg .rdx = some (.ptr 0 8)
  rbx : state.reg .rbx = some (.reg .rbx)
  r12 : state.reg .r12 = some (.reg .r12)
  rbp : state.reg .rbp = some (.ptr 0 8)
  r14 : state.reg .r14 = some (.ptr 0 32)
  r13 : state.reg .r13 = some (.ptr 0 88)
  r15 : state.reg .r15 = some (.ptr 0 (Int.ofNat (gOff (max 2 (j.val + 1)))))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entry
sym_block run_b1 := exec b1 plain
sym_block run_b2 := exec b2 firstMul
sym_block run_b3 := exec b3 products
sym_block run_b4 := exec b4 products
sym_block run_b5 := exec b5 products
sym_block run_b6 := exec b6 products
sym_block run_b7 := exec b7 products
sym_block run_b8 := exec b8 products
sym_block run_b9 := exec b9 products
sym_block run_b10 := exec b10 firstFrob
sym_block run_b11 := exec b11 (frob 1)
sym_block run_b12 := exec b12 (frob 2)
sym_block run_b13 := exec b13 (frob 3)
sym_block run_b14 := exec b14 (frob 4)
sym_block run_b15 := exec b15 (frob 5)
sym_block run_b16 := exec b16 (frob 6)
sym_block run_b17 := exec b17 (frob 7)
sym_block run_b18 := exec b18 last
sym_block run_b19 := exec b19 plain

public instance (w : Write) (r o n : Nat) : Decidable (Within w r o n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

local macro "copy_cert" : tactic => `(tactic| (unfold Copy24; repeat' apply And.intro; all_goals native_decide))
local macro "prod_cert" hp:ident run:ident : tactic => `(tactic|
  exact ⟨_, $hp, by native_decide, rfl, $run, by native_decide, by native_decide, by copy_cert,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
local macro "frob_cert" hp:ident run:ident : tactic => `(tactic|
  exact ⟨_, $hp, by native_decide, rfl, $run, by native_decide, by native_decide, by copy_cert,
    by copy_cert, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

public noncomputable def productBlocks (j : Fin 7) : ProductCert j := Classical.choice (by
  fin_cases j <;> constructor
  · prod_cert b3_in_code run_b3
  · prod_cert b4_in_code run_b4
  · prod_cert b5_in_code run_b5
  · prod_cert b6_in_code run_b6
  · prod_cert b7_in_code run_b7
  · prod_cert b8_in_code run_b8
  · prod_cert b9_in_code run_b9)

public noncomputable def frobeniusBlocks (j : Fin 7) : FrobCert j := Classical.choice (by
  fin_cases j <;> constructor
  · frob_cert b11_in_code run_b11
  · frob_cert b12_in_code run_b12
  · frob_cert b13_in_code run_b13
  · frob_cert b14_in_code run_b14
  · frob_cert b15_in_code run_b15
  · frob_cert b16_in_code run_b16
  · frob_cert b17_in_code run_b17)

end NativeRustcVmX64.Ring.Coeff
