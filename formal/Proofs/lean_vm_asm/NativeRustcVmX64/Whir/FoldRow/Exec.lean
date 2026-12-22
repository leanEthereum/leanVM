module

public import NativeRustcVmX64.Whir.MathFrame
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRow
public meta import Bridge.NativeRustcVmX64.Code.Vm.FoldRow
public meta import NativeRustcVmX64.Whir.MathFrame

/-!
Region 0 starts at the 8-byte outgoing return slot. The frame saves the result and lanes
pointers at 8 and 16, the end of the challenge slice at 24, and the current challenge and
half-width at 32 and 40. The product and the sum of the two input lanes occupy 48–71 and
72–95. The six saved registers start at 96.
-/

namespace NativeRustcVmX64.Whir.FoldRow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FoldRow NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (keepsRegs keepsAll freeRegs restores)

@[expose] public section

abbrev frameBytes : Nat := 144
abbrev entryS : SState := frameS frameBytes
abbrev bodyS : SState := midS frameBytes

-- RBX is biased by 16, so the double-stride base is biased by 32.
def pairKey : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rbx) (.lit 2))
def laneKey : Sym := .bin .add .W64 (.reg .r14) (.reg .rbx)

def pairS : SState := init [152, 48] [(.rsp, .ptr 0 8)] [] [] [(pairKey, 1, 32)]
def laneS : SState := init [152, 24] [(.rsp, .ptr 0 8)] [] [] [(laneKey, 1, 16)]

def copyS : SState :=
  ((init [152, 24, 24] [(.rsp, .ptr 0 8)]).withKnownBytes 0 8 8 (.ptr 1 0))
    |>.withKnownBytes 0 16 8 (.ptr 2 0)
def zeroS : SState :=
  (init [152, 24] [(.rsp, .ptr 0 8)]).withKnownBytes 0 8 8 (.ptr 1 0)

def prologue : List Directive := b0.take 8
def saveArgs : List Directive := b0.drop 8

def slots : List (Nat × Reg64) :=
  [(96, .rbx), (104, .r12), (112, .r13), (120, .r14), (128, .r15), (136, .rbp)]

end

set_option Elab.async false

sym_block run_prologue := exec prologue entryS
sym_block run_saveArgs := exec saveArgs bodyS
sym_block run_b1 := exec b1 bodyS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 bodyS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 bodyS
sym_block run_b9 := exec b9 pairS
sym_block run_b10 := exec b10 laneS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 copyS
sym_block run_b13 := exec b13 zeroS
sym_block run_b14 := exec b14 bodyS

public theorem entry_writes : (∀ p ∈ slots, p.1 + 8 ≤ frameBytes ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after prologue entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after prologue entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after prologue entryS).mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) ∧
    (after prologue entryS).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 96 ≤ p.1 ∧ p.1 + 8 ≤ frameBytes := by native_decide

end NativeRustcVmX64.Whir.FoldRow
