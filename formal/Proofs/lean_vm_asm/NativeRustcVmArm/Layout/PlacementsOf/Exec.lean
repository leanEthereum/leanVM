module

public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.PlacementsOf
public meta import Bridge.NativeRustcVmArm.Code.Vm.PlacementsOf
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `placements_of`'s blocks, run by the symbolic executor

The frame: 4448 bytes below the entry's SP, `block_cols` (`0`), `block_sizes` (`768`),
`block_offsets` (`1536`), `offsets` (`2304`), the saved registers (`4368`).

- `entryS`: region 0 the frame. `b0` saves the callee-saved registers it uses, opens the frame,
  calls `memset`.
- `regsS`: blocks without memory.
- `byteS r i`: region 0 the byte at `r + i` (`ldrb [r, i]`): `b4`, `b18`.
- `l6S`: `b6`: region 0 `kappas[c]`, region 1 `block_cols[n]`, region 2 `block_sizes[n]`.
- `l14S`, `l15S`: the second loop's loads (`block_cols[i]`, X9 post-indexed) and its load and store
  (`block_offsets[i]`, `offsets[x11]`).
- `l17S`: `b17`: region 0 the placement's 24 bytes (X9 at byte 16), region 1 `kappas[c]`, region 2
  `offsets[c]`.
- `stS`: `b19`: the placement's 24 bytes (region 0, X9 at byte 16).
- `l22S`: `b22`: region 0 `block_sizes[j]` (X11 post-indexed).
- `retS`: `b27`: the result's 24 bytes (region 0, X19).
- `exitS`: `b29`: region 0 the frame.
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
def frameN : Nat := 4448

def entryS : SState := init [(frameN, true)] (.ptr 0 frameN)
def regsS : SState := init [] .sp
def byteS (p i : XReg) : SState := init [(1, false)] .sp [] [] [] [(idxB p i, 0, 0)]
def l6S : SState := init [(8, false), (8, false), (8, false)] .sp [] [] []
  [(idx .X20 .X8, 0, 0), (idx .X23 .X21, 1, 0), (idx .X25 .X21, 2, 0)]
def l14S : SState := init [(8, false)] .sp [(.X9, .ptr 0 0)]
def l15S : SState :=
  init [(8, false), (8, false)] .sp [(.X8, .ptr 0 0)] [] [] [(idx .X25 .X11, 1, 0)]
def l17S : SState := init [(24, false), (8, false), (8, false)] .sp [(.X9, .ptr 0 16)] [] []
  [(idx .X20 .X8, 1, 0), (idx .X25 .X8, 2, 0)]
def stS : SState := init [(24, false)] .sp [(.X9, .ptr 0 16)]
def l22S : SState := init [(8, false)] .sp [(.X11, .ptr 0 0)]
def retS : SState := init [(24, false)] .sp [(.X19, .ptr 0 0)]
def exitS : SState := init [(frameN, true)] (.ptr 0 0)

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(4368, .X29), (4384, .X30), (4392, .X25), (4400, .X24),
    (4408, .X23), (4416, .X22), (4424, .X21), (4432, .X20), (4440, .X19)]

/-- The callee-saved registers no slot holds. -/
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 (byteS .X24 .X8)
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 l6S
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 l14S
sym_block run_b15 := exec b15 l15S
sym_block run_b16 := exec b16 regsS
sym_block run_b17 := exec b17 l17S
sym_block run_b18 := exec b18 (byteS .X24 .X8)
sym_block run_b19 := exec b19 stS
sym_block run_b20 := exec b20 regsS
sym_block run_b21 := exec b21 regsS
sym_block run_b22 := exec b22 l22S
sym_block run_b23 := exec b23 regsS
sym_block run_b25 := exec b25 regsS
sym_block run_b26 := exec b26 regsS
sym_block run_b27 := exec b27 retS
sym_block run_b29 := exec b29 exitS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ frameN ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ frameN) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

/-- The blocks without memory keep the registers no slot holds and write nothing. -/
public theorem regs_keep : ∀ b ∈ [b1, b2, b3, b5, b7, b8, b9, b10, b11, b12, b13, b16, b20, b21,
    b23, b25, b26], keepsAll regsS (after b regsS) keptRegs = true := by
  decide +kernel

public theorem b4_keep : keepsAll (byteS .X24 .X8) (after b4 (byteS .X24 .X8)) keptRegs = true := by
  decide +kernel
public theorem b18_keep :
    keepsAll (byteS .X24 .X8) (after b18 (byteS .X24 .X8)) keptRegs = true := by
  decide +kernel
public theorem b14_keep : keepsAll l14S (after b14 l14S) keptRegs = true := by decide +kernel
public theorem b22_keep : keepsAll l22S (after b22 l22S) keptRegs = true := by decide +kernel

public theorem b6_facts : keepsAll l6S { after b6 l6S with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b6 l6S).mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b6 l6S).mem = some (.reg .X8, i)) ∧
    (∀ i < 8, findWrite 2 (0 + i) (after b6 l6S).mem = some (.load 0 0 8, i)) := by
  decide +kernel

public theorem b15_facts : keepsAll l15S { after b15 l15S with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b15 l15S).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b15 l15S).mem = some (.load 0 0 8, i)) := by
  decide +kernel

public theorem b17_facts : keepsAll l17S { after b17 l17S with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b17 l17S).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b17 l17S).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b17 l17S).mem = some (.load 1 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b17 l17S).mem = some (.load 2 0 8, i)) := by
  decide +kernel

public theorem b19_facts : keepsAll stS { after b19 stS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b19 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b19 stS).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem b27_facts : keepsAll retS { after b27 retS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b27 retS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b27 retS).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b27 retS).mem = some (.reg .X8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b27 retS).mem =
      some (.bin .lsrv .W64 (.reg .X9) (.reg .X10), i)) := by
  decide +kernel

public theorem b29_restores : restores slots frameN (after b29 exitS) = true ∧
    (after b29 exitS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Layout.PlacementsOf
