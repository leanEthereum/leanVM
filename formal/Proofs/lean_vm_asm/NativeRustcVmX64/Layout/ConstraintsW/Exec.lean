module

public import NativeRustcVmX64.Layout.Common
public import Bridge.NativeRustcVmX64.Code.Vm.ConstraintsW
public meta import Bridge.NativeRustcVmX64.Code.Vm.ConstraintsW
public meta import NativeRustcVmX64.Layout.Common

/-! Only the present row elements 5, 12 and 13 are exposed to the symbolic loads. -/

namespace NativeRustcVmX64.Layout.ConstraintsW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ConstraintsW NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (after freeRegs keepsAll keepsRegs restores)

@[expose] public section

abbrev F : Nat := 144
abbrev entryS : SState := frameS F
abbrev bodyS : SState := midS F

/-- Region 1 starts at the particular element read by the block. -/
def rowS (o : Nat) : SState := init [152, 24] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 (-(o : Int)))]
def outS : SState := init [152, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

def firstStore : List Directive := b10.take 9
def secondCall : List Directive := b10.drop 9
def secondStore : List Directive := b11.take 6
def epilogue : List Directive := b11.drop 6

def slots : List (Nat × Reg64) := [(136, .r15), (128, .r14), (120, .r13), (112, .r12), (104, .rbx)]

def Writes3 (s : SState) (r o : Nat) (a b c : Sym) : Prop :=
  (∀ i < 8, findWrite r (o + i) s.mem = some (a, i)) ∧
  (∀ i < 8, findWrite r (o + 8 + i) s.mem = some (b, i)) ∧
  (∀ i < 8, findWrite r (o + 16 + i) s.mem = some (c, i))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (rowS 120)
sym_block run_b3 := exec b3 (rowS 288)
sym_block run_b4 := exec b4 (rowS 312)
sym_block run_b5 := exec b5 (after b0 entryS)
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 bodyS
sym_block run_b9 := exec b9 bodyS
sym_block run_firstStore := exec firstStore outS
sym_block run_secondCall := exec secondCall bodyS
sym_block run_secondStore := exec secondStore outS
sym_block run_epilogue := exec epilogue bodyS

public theorem b5_ret : (after b5 (after b0 entryS)).reg .rsp = some (.ptr 0 152) ∧
    keeps entryS (after b5 (after b0 entryS)) = true ∧ (after b5 (after b0 entryS)).mem = [] ∧
    (after b5 (after b0 entryS)).reg .rax = some (.lit 0) := by decide +kernel

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ F ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem b2_write : keepsRegs (rowS 120) (after b2 (rowS 120)) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b2 (rowS 120)).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    Writes3 (after b2 (rowS 120)) 0 56 (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) := by
  unfold Writes3
  decide +kernel

public theorem b3_write : keepsRegs (rowS 288) (after b3 (rowS 288)) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b3 (rowS 288)).mem, w.r = 0 ∧ w.off + w.n ≤ 56) ∧
    Writes3 (after b3 (rowS 288)) 0 32 (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) := by
  unfold Writes3
  decide +kernel

public theorem b4_keeps : keepsAll (rowS 312) (after b4 (rowS 312)) (freeRegs slots) = true := by decide +kernel

public theorem b6_write : keepsRegs bodyS (after b6 bodyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b6 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    Writes3 (after b6 bodyS) 0 56 (.lit 0) (.lit 0) (.lit 0) := by
  unfold Writes3
  decide +kernel

public theorem b7_write : keepsRegs bodyS (after b7 bodyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b7 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 56) ∧
    Writes3 (after b7 bodyS) 0 32 (.lit 0) (.lit 0) (.lit 0) := by
  unfold Writes3
  decide +kernel

public theorem b8_keeps : keepsAll bodyS (after b8 bodyS) (freeRegs slots) = true := by decide +kernel

public theorem b9_call : keepsRegs bodyS (after b9 bodyS) (freeRegs slots) = true ∧
    (after b9 bodyS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b9 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) := by decide +kernel

public theorem first_store : keepsRegs outS (after firstStore outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after firstStore outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    Writes3 (after firstStore outS) 1 0
      (.bin .xor .W64 (.load 0 8 8) (.reg .r15))
      (.bin .xor .W64 (.load 0 16 8) (.reg .r12))
      (.bin .xor .W64 (.load 0 24 8) (.reg .r13)) := by
  unfold Writes3
  decide +kernel

public theorem second_call : keepsRegs bodyS (after secondCall bodyS) (freeRegs slots) = true ∧
    (after secondCall bodyS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after secondCall bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 32) ∧
    Writes3 (after secondCall bodyS) 0 8 (.bin .xor .W64 (.reg .r15) (.lit 1)) (.reg .r12) (.reg .r13) := by
  unfold Writes3
  decide +kernel

public theorem second_store : keepsRegs outS (after secondStore outS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after secondStore outS).mem, w.r = 1 ∧ w.off + w.n ≤ 48) ∧
    firstOverlap 1 0 24 (after secondStore outS).mem = none ∧
    Writes3 (after secondStore outS) 1 24 (.load 0 80 8) (.load 0 88 8) (.load 0 96 8) := by
  unfold Writes3
  decide +kernel

public theorem epilogue_restores : restores slots F (after epilogue bodyS) = true ∧
    (after epilogue bodyS).mem = [] ∧ (after epilogue bodyS).reg .rax = some (.lit 2) := by decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 104 ≤ p.1 ∧ p.1 + 8 ≤ F := by decide

end NativeRustcVmX64.Layout.ConstraintsW
