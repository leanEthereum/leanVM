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

/-- Level `0`'s two-word turn: the row's words `rax` and `rax + 1`, two lanes at `r8 - 40`. -/
def loopS : SState := init [16, 16, 48] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rax) (.lit 8)), 1, 0), (.reg .r8, 2, 40)]

/-- Level `0`'s last word of an odd row and its lane. -/
def oneS : SState := init [16, 8, 24] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rax) (.lit 8)), 1, 0),
    (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)), 2, 0)]

/-- One zero lane, at byte `rax` of the lanes. -/
def zeroS : SState := init [16, 24] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rcx) (.reg .rax), 1, 0)]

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
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 pairS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 tailS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 loopS
sym_block run_b13 := exec b13 bodyS
sym_block run_b14 := exec b14 oneS
sym_block run_b15 := exec b15 bodyS
sym_block run_b16 := exec b16 bodyS
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 zeroS
sym_block run_b19 := exec b19 bodyS

public theorem pro_b0 : ProOk 8 0 slots (after b0 entryS) = true := by decide +kernel
public theorem pro_writes : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel

public theorem mid_b1 : MidOk 8 0 slots (after b1 bodyS) = true ∧
    (after b1 bodyS).mem = [] := by decide +kernel
public theorem mid_b2 : MidOk 8 0 slots (after b2 bodyS) = true ∧
    (after b2 bodyS).mem = [] := by decide +kernel
public theorem mid_b3 : MidOk 8 0 slots (after b3 bodyS) = true ∧
    (after b3 bodyS).mem = [] := by decide +kernel
public theorem mid_b4 : MidOk 8 0 slots (after b4 bodyS) = true ∧
    (after b4 bodyS).mem = [] := by decide +kernel
public theorem mid_b5 : MidOk 8 0 slots (after b5 bodyS) = true ∧
    (after b5 bodyS).mem = [] := by decide +kernel
public theorem mid_b6 : MidOk 8 0 slots (after b6 bodyS) = true ∧
    (after b6 bodyS).mem = [] := by decide +kernel
public theorem mid_b7 : MidOk 8 0 slots (after b7 bodyS) = true ∧
    (after b7 bodyS).mem = [] := by decide +kernel
public theorem mid_b9 : MidOk 8 0 slots (after b9 bodyS) = true ∧
    (after b9 bodyS).mem = [] := by decide +kernel
public theorem mid_b11 : MidOk 8 0 slots (after b11 bodyS) = true ∧
    (after b11 bodyS).mem = [] := by decide +kernel
public theorem mid_b13 : MidOk 8 0 slots (after b13 bodyS) = true ∧
    (after b13 bodyS).mem = [] := by decide +kernel
public theorem mid_b15 : MidOk 8 0 slots (after b15 bodyS) = true ∧
    (after b15 bodyS).mem = [] := by decide +kernel
public theorem mid_b17 : MidOk 8 0 slots (after b17 bodyS) = true ∧
    (after b17 bodyS).mem = [] := by decide +kernel

public theorem epi_b16 : EpiOk 8 slots (after b16 bodyS) = true ∧
    (after b16 bodyS).mem = [] := by decide +kernel
public theorem epi_b19 : EpiOk 8 slots (after b19 bodyS) = true ∧
    (after b19 bodyS).mem = [] := by decide +kernel

@[expose] public section

/-- The window stores the successive triples unchanged. -/
def copyVal (j t : Nat) : Sym := .load 1 (24 * j + 8 * t) 8

/-- The window stores the row's words in limb zero, zero elsewhere. -/
def wordVal (j t : Nat) : Sym := if t = 0 then .load 1 (8 * j) 8 else .lit 0

/-- Zero lanes. -/
def zeroVal (_ _ : Nat) : Sym := .lit 0

/-- One write certificate per lane and limb of region `r`, and no writes outside the window. -/
def WriteOk (r : Nat) (S : SState) (n : Nat) (val : Nat → Nat → Sym) : Prop :=
  (∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ 24 * n) ∧
    ∀ j < n, ∀ t < 3, ∀ i < 8, findWrite r (24 * j + 8 * t + i) S.mem = some (val j t, i)

/-- A window's writes by a block that keeps the frame. -/
def WindowOk (r : Nat) (S : SState) (n : Nat) (val : Nat → Nat → Sym) : Prop :=
  MidOk 8 0 slots S = true ∧ WriteOk r S n val

end

public theorem win_b8 : WindowOk 2 (after b8 pairS) 2 copyVal := by
  unfold WindowOk WriteOk
  decide +kernel
public theorem tail_b10 : EpiOk 8 slots (after b10 tailS) = true ∧ WriteOk 2 (after b10 tailS) 1 copyVal := by
  unfold WriteOk
  decide +kernel
public theorem win_b12 : WindowOk 2 (after b12 loopS) 2 wordVal := by
  unfold WindowOk WriteOk
  decide +kernel
public theorem win_b14 : WindowOk 2 (after b14 oneS) 1 wordVal := by
  unfold WindowOk WriteOk
  decide +kernel
public theorem win_b18 : WindowOk 1 (after b18 zeroS) 1 zeroVal := by
  unfold WindowOk WriteOk
  decide +kernel

end NativeRustcVmX64.Whir.LanesOf
