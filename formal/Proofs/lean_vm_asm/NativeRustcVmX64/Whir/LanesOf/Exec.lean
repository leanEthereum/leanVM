module

public import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public import Bridge.NativeRustcVmX64.Code.Vm.LanesOf
public meta import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public meta import Bridge.NativeRustcVmX64.Code.Vm.LanesOf

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf NativeRustcVmX64.Field

open NativeRustcVmX64.Transcript (ProOk MidOk EpiOk)

@[expose] public section

/-- The saved RBX at the bottom of the eight-byte frame. -/
def slots : List (Nat × Reg64) := [(0, .rbx)]

abbrev entryS : SState := frameS 8
abbrev bodyS : SState := init [16] [(.rsp, .ptr 0 0)]

/-- One reversed base-field row word and its destination lane. -/
def revS : SState := init [16, 8, 24] [(.rsp, .ptr 0 0), (.rax, .ptr 1 8), (.rdi, .ptr 2 0)]

/-- Four reversed base-field row words and their destination lanes. -/
def quadS : SState := init [16, 32, 96] [(.rsp, .ptr 0 0), (.rax, .ptr 1 0), (.rdi, .ptr 2 0)]

/-- Two consecutive extension lanes, relative to the pointers used by the unrolled loop. -/
def pairS : SState := init [16, 48, 48] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.reg .r9), 1, 40), (.bin .add .W64 (.reg .rcx) (.reg .r9), 2, 40)]

/-- The last triple of row words. -/
def tailS : SState :=
  let off := Sym.bin .add .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.reg .rdx) (.lit 3)) (.lit 2))
  init [16, 24, 24] [(.rsp, .ptr 0 0)] [] []
    [(.bin .add .W64 (.reg .rsi) off, 1, 0), (.bin .add .W64 (.reg .rcx) off, 2, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 bodyS
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 revS
sym_block run_b8 := exec b8 bodyS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 bodyS
sym_block run_b11 := exec b11 pairS
sym_block run_b12 := exec b12 bodyS
sym_block run_b13 := exec b13 tailS
sym_block run_b14 := exec b14 bodyS
sym_block run_b15 := exec b15 bodyS
sym_block run_b16 := exec b16 bodyS
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 quadS
sym_block run_b19 := exec b19 bodyS
sym_block run_b20 := exec b20 bodyS

public theorem pro_b0 : ProOk 8 0 slots (after b0 entryS) = true := by decide +kernel
public theorem pro_writes : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel

public theorem mid_b1 : MidOk 8 0 slots (after b1 bodyS) = true ∧
    (after b1 bodyS).mem = [] := by decide +kernel
public theorem mid_b3 : MidOk 8 0 slots (after b3 bodyS) = true ∧
    (after b3 bodyS).mem = [] := by decide +kernel
public theorem mid_b4 : MidOk 8 0 slots (after b4 bodyS) = true ∧
    (after b4 bodyS).mem = [] := by decide +kernel
public theorem mid_b5 : MidOk 8 0 slots (after b5 bodyS) = true ∧
    (after b5 bodyS).mem = [] := by decide +kernel
public theorem mid_b6 : MidOk 8 0 slots (after b6 bodyS) = true ∧
    (after b6 bodyS).mem = [] := by decide +kernel
public theorem mid_b8 : MidOk 8 0 slots (after b8 bodyS) = true ∧
    (after b8 bodyS).mem = [] := by decide +kernel
public theorem mid_b10 : MidOk 8 0 slots (after b10 bodyS) = true ∧
    (after b10 bodyS).mem = [] := by decide +kernel
public theorem mid_b12 : MidOk 8 0 slots (after b12 bodyS) = true ∧
    (after b12 bodyS).mem = [] := by decide +kernel
public theorem mid_b16 : MidOk 8 0 slots (after b16 bodyS) = true ∧
    (after b16 bodyS).mem = [] := by decide +kernel
public theorem mid_b17 : MidOk 8 0 slots (after b17 bodyS) = true ∧
    (after b17 bodyS).mem = [] := by decide +kernel
public theorem mid_b19 : MidOk 8 0 slots (after b19 bodyS) = true ∧
    (after b19 bodyS).mem = [] := by decide +kernel
public theorem mid_b2 : MidOk 8 0 slots (after b2 bodyS) = true ∧
    (after b2 bodyS).mem = [] := by decide +kernel

public theorem epi_b9 : EpiOk 8 slots (after b9 bodyS) = true ∧
    (after b9 bodyS).mem = [] := by decide +kernel
public theorem epi_b14 : EpiOk 8 slots (after b14 bodyS) = true ∧
    (after b14 bodyS).mem = [] := by decide +kernel
public theorem epi_b15 : EpiOk 8 slots (after b15 bodyS) = true ∧
    (after b15 bodyS).mem = [] := by decide +kernel
public theorem epi_b20 : EpiOk 8 slots (after b20 bodyS) = true ∧
    (after b20 bodyS).mem = [] := by decide +kernel

@[expose] public section

/-- The window stores the successive triples unchanged. -/
def copyVal (j t : Nat) : Sym := .load 1 (24 * j + 8 * t) 8

/-- The window stores the reversed words in limb zero, zero elsewhere. -/
def revVal (n j t : Nat) : Sym := if t = 0 then .load 1 (8 * (n - 1 - j)) 8 else .lit 0

/-- One write certificate per lane and limb, and no writes outside the window. -/
def WindowOk (S : SState) (n : Nat) (val : Nat → Nat → Sym) : Prop :=
  MidOk 8 0 slots S = true ∧ (∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 24 * n) ∧
    ∀ j < n, ∀ t < 3, ∀ i < 8, findWrite 2 (24 * j + 8 * t + i) S.mem = some (val j t, i)

end

public theorem win_b7 : WindowOk (after b7 revS) 1 (revVal 1) := by
  unfold WindowOk
  decide +kernel
public theorem win_b11 : WindowOk (after b11 pairS) 2 copyVal := by
  unfold WindowOk
  decide +kernel
public theorem win_b13 : WindowOk (after b13 tailS) 1 copyVal := by
  unfold WindowOk
  decide +kernel
public theorem win_b18 : WindowOk (after b18 quadS) 4 (revVal 4) := by
  unfold WindowOk
  decide +kernel

end NativeRustcVmX64.Whir.LanesOf
