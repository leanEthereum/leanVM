module

public import NativeRustcVmArm.Arrays.Dot.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.SumE
public meta import Bridge.NativeRustcVmArm.Code.Vm.SumE
public meta import NativeRustcVmArm.Arrays.Common

namespace NativeRustcVmArm.Arrays.SumE

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumE

@[expose] public section

abbrev regsS : SState := init [] .sp
abbrev entryS : SState := init [(32, true)] (.ptr 0 32)
abbrev frameS : SState := init [(32, true)] (.ptr 0 0)
abbrev blkS (o : Int) : SState := init [(96, false)] .sp [(.X1, .ptr 0 o)]
abbrev tailS : SState := init [(24, false)] .sp [(.X12, .ptr 0 16)]
abbrev outS : SState := init [(24, false)] .sp [(.X0, .ptr 0 0)]

def slots : List (Nat × XReg) := [(0, .X22), (8, .X21), (16, .X20), (24, .X19)]

def keptRegs : List XReg := (calleeRegs.filter fun r ↦ !inSlots slots r) ++ [.X0, .X1, .X2, .X30]

def b11a : List Directive := b11.take 3

def b11b : List Directive := b11.drop 3

-- In the unrolled blocks, four partial sums are held in interleaved triples.
def lanes : List (XReg × Nat) :=
  [(.X9, 0), (.X11, 8), (.X16, 16), (.X12, 24), (.X15, 32), (.X18, 40),
    (.X10, 48), (.X13, 56), (.X3, 64), (.X14, 72), (.X17, 80), (.X4, 88)]

def Adds (s : SState) : Prop := ∀ p ∈ lanes,
  s.reg p.1 = some (.bin .eor .W64 (.load 0 p.2 8) (.reg p.1))

end

set_option Elab.async false

sym_block run_entry := exec b0 entryS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 outS
sym_block run_b4 := exec b4 (blkS 0)
sym_block run_b5 := exec b5 (blkS (-96))
sym_block run_b6 := exec b6 (blkS (-192))
sym_block run_b7 := exec b7 (blkS (-288))
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 tailS
sym_block run_b11a := exec b11a frameS
sym_block run_b11b := exec b11b outS

public theorem entry_frame : (∀ p ∈ slots, p.1 + 8 ≤ 32 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b1 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 32) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b1 entryS).reg r = some (.reg r)) := by
  decide +kernel

public theorem b2_keeps : keepsAll regsS (after b2 regsS) keptRegs = true := by decide +kernel
public theorem b4_keeps : keepsAll (blkS 0) (after b4 (blkS 0)) keptRegs = true := by decide +kernel
public theorem b5_keeps : keepsAll (blkS (-96)) (after b5 (blkS (-96))) keptRegs = true := by decide +kernel
public theorem b6_keeps : keepsAll (blkS (-192)) (after b6 (blkS (-192))) keptRegs = true := by decide +kernel
public theorem b7_keeps : keepsAll (blkS (-288)) (after b7 (blkS (-288))) keptRegs = true := by decide +kernel
public theorem b8_keeps : keepsAll regsS (after b8 regsS) keptRegs = true := by decide +kernel
public theorem b9_keeps : keepsAll regsS (after b9 regsS) keptRegs = true := by decide +kernel
public theorem b10_keeps : keepsAll tailS (after b10 tailS) keptRegs = true := by decide +kernel
public theorem b5_adds : Adds (after b5 (blkS (-96))) := by unfold Adds; decide +kernel
public theorem b6_adds : Adds (after b6 (blkS (-192))) := by unfold Adds; decide +kernel
public theorem b7_adds : Adds (after b7 (blkS (-288))) := by unfold Adds; decide +kernel

public theorem b11a_slots : ∀ p ∈ slots, (after b11a frameS).reg p.2 = some (.load 0 p.1 8) := by
  decide +kernel

public theorem b11a_other : ∀ r ∈ calleeRegs, inSlots slots r = false →
    (after b11a frameS).reg r = some (.reg r) := by decide +kernel

end NativeRustcVmArm.Arrays.SumE
