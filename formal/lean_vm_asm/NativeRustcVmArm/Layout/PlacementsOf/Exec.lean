module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Code.Vm.PlacementsOf
public meta import NativeRustcVmArm.Code.Vm.PlacementsOf
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `placements_of`'s blocks, run by the symbolic executor

The frame: 5152 bytes below the entry's SP, `block_cols` (`0`), `block_sizes` (`1264`),
`block_offsets` (`2528`), `offsets` (`3792`), the saved registers (`5056`).

- `entryS`: region 0 the frame. `b0` saves X19-X30, opens the frame, calls `memset`.
- `regsS`: blocks without memory.
- `byteS r i`: region 0 the byte at `r + i` (`ldrb [r, i]`): `b4`, `b5`, `b21a`, `b26`.
- `l7S`: `b7`: region 0 `kappas[c]`, region 1 `block_cols[n]`, region 2 `block_sizes[n]`.
- `l15S`, `l16S`: the second loop's loads (`block_cols[i]`, X9 post-indexed) and its load and store
  (`block_offsets[i]`, `offsets[x11]`).
- `l17S`: `b17`: region 0 the frame (SP), `offsets[4]`.
- `kapS`: `b21b`: region 0 `kappas[c]`. `b21` and `b27` run in two parts (their loads need not be
  apart from what follows).
- `l20S`: `b27a`: region 0 `offsets[c]`.
- `stS`: `b20`, `b24`, `b27b`: the placement's 24 bytes (region 0, X10 at byte 16).
- `l30S`: `b30`: region 0 `block_sizes[j]` (X11 post-indexed).
- `retS`: `b35`: the result's 24 bytes (region 0, X19).
- `exitS`: `b37`: region 0 the frame.
-/

namespace NativeRustcVmArm.Layout.PlacementsOf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PlacementsOf NativeRustcVmArm.Arrays

@[expose] public section

/-- `[p, i, lsl #3]`'s address. -/
def idx (p i : XReg) : Sym :=
  mkBin .add .W64 (.reg p) (mkUn (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg i))
/-- `[p, i]`'s address (bytes). -/
def idxB (p i : XReg) : Sym :=
  mkBin .add .W64 (.reg p) (mkUn (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg i))

/-- The frame, its size. -/
def frameN : Nat := 5152

def entryS : SState := init [(frameN, true)] (.ptr 0 frameN)
def regsS : SState := init [] .sp
def byteS (p i : XReg) : SState := init [(1, false)] .sp [] [] [] [(idxB p i, 0, 0)]
def l7S : SState := init [(8, false), (8, false), (8, false)] .sp [] [] []
  [(idx .X20 .X8, 0, 0), (idx .X26 .X21, 1, 0), (idx .X27 .X21, 2, 0)]
def l15S : SState := init [(8, false)] .sp [(.X9, .ptr 0 0)]
def l16S : SState :=
  init [(8, false), (8, false)] .sp [(.X8, .ptr 0 0)] [] [] [(idx .X26 .X11, 1, 0)]
def l17S : SState := init [(frameN, true)] (.ptr 0 0)
def l20S : SState := init [(8, false)] .sp [] [] [] [(idx .X26 .X9, 0, 0)]
def stS : SState := init [(24, false)] .sp [(.X10, .ptr 0 16)]
/-- Region 0 `kappas[c]`, at `[x20, x9, lsl #3]`. -/
def kapS : SState := init [(8, false)] .sp [] [] [] [(idx .X20 .X9, 0, 0)]
def l30S : SState := init [(8, false)] .sp [(.X11, .ptr 0 0)]
def retS : SState := init [(24, false)] .sp [(.X19, .ptr 0 0)]
def exitS : SState := init [(frameN, true)] (.ptr 0 0)

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(5056, .X29), (5072, .X30), (5080, .X27), (5088, .X26), (5096, .X25), (5104, .X24),
    (5112, .X23), (5120, .X22), (5128, .X21), (5136, .X20), (5144, .X19)]

/-- The callee-saved registers no slot holds. -/
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

/-- `b21`'s byte load. -/
def b21a : List Directive := b21.take 2
/-- `b21`'s log-size load and test. -/
def b21b : List Directive := b21.drop 2
/-- `b27`'s offset load. -/
def b27a : List Directive := b27.take 1
/-- `b27`'s store. -/
def b27b : List Directive := b27.drop 1

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 (byteS .X24 .X8)
sym_block run_b5 := exec b5 (byteS .X25 .X8)
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 l7S
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 l15S
sym_block run_b16 := exec b16 l16S
sym_block run_b17 := exec b17 l17S
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 regsS
sym_block run_b20 := exec b20 stS
sym_block run_b21a := exec b21a (byteS .X24 .X9)
sym_block run_b21b := exec b21b kapS
sym_block run_b22 := exec b22 regsS
sym_block run_b23 := exec b23 regsS
sym_block run_b24 := exec b24 stS
sym_block run_b25 := exec b25 regsS
sym_block run_b26 := exec b26 (byteS .X25 .X9)
sym_block run_b27a := exec b27a l20S
sym_block run_b27b := exec b27b stS
sym_block run_b28 := exec b28 regsS
sym_block run_b29 := exec b29 regsS
sym_block run_b30 := exec b30 l30S
sym_block run_b31 := exec b31 regsS
sym_block run_b32 := exec b32 regsS
sym_block run_b33 := exec b33 regsS
sym_block run_b34 := exec b34 regsS
sym_block run_b35 := exec b35 retS
sym_block run_b37 := exec b37 exitS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ frameN ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ frameN) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

/-- The blocks without memory keep the registers no slot holds and write nothing. -/
public theorem regs_keep : ∀ b ∈ [b1, b2, b3, b6, b8, b9, b10, b11, b12, b13, b14, b18, b19, b22,
    b23, b25, b28, b29, b31, b32, b33, b34], keepsAll regsS (after b regsS) keptRegs = true := by
  decide +kernel

public theorem b4_keep : keepsAll (byteS .X24 .X8) (after b4 (byteS .X24 .X8)) keptRegs = true := by
  decide +kernel
public theorem b5_keep : keepsAll (byteS .X25 .X8) (after b5 (byteS .X25 .X8)) keptRegs = true := by
  decide +kernel
public theorem b26_keep :
    keepsAll (byteS .X25 .X9) (after b26 (byteS .X25 .X9)) keptRegs = true := by
  decide +kernel
public theorem b15_keep : keepsAll l15S (after b15 l15S) keptRegs = true := by decide +kernel
public theorem b17_keep : keepsAll l17S (after b17 l17S) keptRegs = true := by decide +kernel
public theorem b21a_keep : keepsAll (byteS .X24 .X9) (after b21a (byteS .X24 .X9)) keptRegs =
    true := by
  decide +kernel
public theorem b21b_keep : keepsAll kapS (after b21b kapS) keptRegs = true := by decide +kernel
public theorem b27a_keep : keepsAll l20S (after b27a l20S) keptRegs = true := by decide +kernel
public theorem b30_keep : keepsAll l30S (after b30 l30S) keptRegs = true := by decide +kernel

public theorem b7_facts : keepsAll l7S { after b7 l7S with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b7 l7S).mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b7 l7S).mem = some (.reg .X8, i)) ∧
    (∀ i < 8, findWrite 2 (0 + i) (after b7 l7S).mem = some (.load 0 0 8, i)) := by
  decide +kernel

public theorem b16_facts : keepsAll l16S { after b16 l16S with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b16 l16S).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b16 l16S).mem = some (.load 0 0 8, i)) := by
  decide +kernel

public theorem b24_facts : keepsAll stS { after b24 stS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b24 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b24 stS).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b24 stS).mem = some (.reg .X11, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b24 stS).mem = some (.reg .X12, i)) := by
  decide +kernel

public theorem b27b_facts : keepsAll stS { after b27b stS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b27b stS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b27b stS).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b27b stS).mem = some (.reg .X11, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b27b stS).mem = some (.reg .X12, i)) := by
  decide +kernel

public theorem b20_facts : keepsAll stS { after b20 stS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b20 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b20 stS).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem b35_facts : keepsAll retS { after b35 retS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b35 retS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b35 retS).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b35 retS).mem = some (.reg .X8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b35 retS).mem =
      some (.bin .lsrv .W64 (.reg .X9) (.reg .X10), i)) := by
  decide +kernel

public theorem b37_restores : restores slots frameN (after b37 exitS) = true ∧
    (after b37 exitS).mem = [] := by
  decide +kernel

public theorem b21a_in_code : b21a.IsInfixAt code b21Offset :=
  (List.take_prefix 2 b21).trans b21_in_code

public theorem b21b_in_code : b21b.IsInfixAt code (b21Offset + 2) := by
  obtain ⟨t, ht⟩ := b21_in_code
  refine ⟨t, ?_⟩
  rw [show code.drop (b21Offset + 2) = (code.drop b21Offset).drop 2 by rw [List.drop_drop]]
  rw [← ht, List.drop_append_of_le_length (by decide)]
  rfl

public theorem b27a_in_code : b27a.IsInfixAt code b27Offset :=
  (List.take_prefix 1 b27).trans b27_in_code

public theorem b27b_in_code : b27b.IsInfixAt code (b27Offset + 1) := by
  obtain ⟨t, ht⟩ := b27_in_code
  refine ⟨t, ?_⟩
  rw [show code.drop (b27Offset + 1) = (code.drop b27Offset).drop 1 by rw [List.drop_drop]]
  rw [← ht, List.drop_append_of_le_length (by decide)]
  rfl

end NativeRustcVmArm.Layout.PlacementsOf
