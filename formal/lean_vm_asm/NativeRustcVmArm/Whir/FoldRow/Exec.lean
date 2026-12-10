module

public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVmArm.Code.Vm.FoldRow
public meta import NativeRustcVmArm.Code.Vm.FoldRow
public meta import NativeRustcVmArm.Whir.Common

/-!
# `fold_row`'s blocks, run by the symbolic executor

rustc unrolled the rounds into six copies (round `r` at blocks `7r - 6` to `7r`, round 6 at
`b36` to `b43`, `b44` the end). The frame is 128 bytes below the entry's SP: `x` at SP, `n` at
SP + 8, the rounds' count at SP + 16, `values` at SP + 24, the saved registers from SP + 32.
- `entryS` (region 0 the frame below SP): `b0`;
- `regsS` (no region): the branches;
- `frS` (region 0 the frame from SP): the spills, the counts, the pointers;
- `hd1S` (region 0 the first round, X3): `b1`; `hdS r` (region 0 the frame, region 1 the first
  `r` rounds, X22): the other rounds' heads;
- `ldS` (region 0 the lanes `2i`, `2i + 1`, X20 − 16): the loads; `stS` (region 0 lane `i`,
  X29 − 8): the store; `ldS6`, `stS6` round 6's (X27, X23);
- `exitS` (region 0 the frame, region 1 lane `0`, the spilled `values`): `b44`.
-/

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow

@[expose] public section

def entryS : SState := init [(128, true)] (.ptr 0 128)
def regsS : SState := init [] .sp
def frS : SState := init [(128, true)] (.ptr 0 0)
def hd1S : SState := init [(32, false)] .sp [(.X3, .ptr 0 0)]
def hdS (r : Nat) : SState := init [(128, true), (32 * r, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
def ldS : SState := init [(32, false)] .sp [(.X20, .ptr 0 16)]
def stS : SState := init [(16, false)] .sp [(.X29, .ptr 0 8)]
def ldS6 : SState := init [(32, false)] .sp [(.X27, .ptr 0 16)]
def stS6 : SState := init [(16, false)] .sp [(.X23, .ptr 0 8)]
def exitS : SState := init [(128, true), (16, false)] (.ptr 0 0) [] [] [] [(.load 0 24 8, 1, 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(32, .X29), (40, .X30), (48, .X28), (56, .X27), (64, .X26), (72, .X25), (80, .X24),
    (88, .X23), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 hd1S
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 ldS
sym_block run_b6 := exec b6 stS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 (hdS 2)
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 frS
sym_block run_b12 := exec b12 ldS
sym_block run_b13 := exec b13 stS
sym_block run_b14 := exec b14 frS
sym_block run_b15 := exec b15 (hdS 3)
sym_block run_b16 := exec b16 regsS
sym_block run_b17 := exec b17 frS
sym_block run_b18 := exec b18 frS
sym_block run_b19 := exec b19 ldS
sym_block run_b20 := exec b20 stS
sym_block run_b21 := exec b21 frS
sym_block run_b22 := exec b22 (hdS 4)
sym_block run_b23 := exec b23 regsS
sym_block run_b24 := exec b24 frS
sym_block run_b25 := exec b25 frS
sym_block run_b26 := exec b26 ldS
sym_block run_b27 := exec b27 stS
sym_block run_b28 := exec b28 frS
sym_block run_b29 := exec b29 (hdS 5)
sym_block run_b30 := exec b30 regsS
sym_block run_b31 := exec b31 frS
sym_block run_b32 := exec b32 frS
sym_block run_b33 := exec b33 ldS
sym_block run_b34 := exec b34 stS
sym_block run_b35 := exec b35 frS
sym_block run_b36 := exec b36 (hdS 6)
sym_block run_b37 := exec b37 regsS
sym_block run_b38 := exec b38 frS
sym_block run_b39 := exec b39 frS
sym_block run_b40 := exec b40 ldS6
sym_block run_b41 := exec b41 stS6
sym_block run_b42 := exec b42 regsS
sym_block run_b43 := exec b43 regsS
sym_block run_b44 := exec b44 exitS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 128 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 128) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel
public theorem b1_keeps : keepsRegs hd1S (after b1 hd1S) (freeRegs slots) = true ∧
    (after b1 hd1S).mem = [] := by decide +kernel
public theorem b2_keeps : keepsRegs frS (after b2 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b2 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by decide +kernel
public theorem b3_keeps : keepsRegs frS (after b3 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b3 frS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b4_keeps : keepsRegs frS (after b4 frS) (freeRegs slots) = true ∧
    (after b4 frS).mem = [] := by decide +kernel
public theorem b5_keeps : keepsRegs ldS (after b5 ldS) (freeRegs slots) = true ∧
    (after b5 ldS).mem = [] := by decide +kernel
public theorem b6_keeps : keepsRegs stS (after b6 stS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b6 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b7_keeps : keepsRegs frS (after b7 frS) (freeRegs slots) = true ∧
    (after b7 frS).mem = [] := by decide +kernel
public theorem b8_keeps : keepsRegs (hdS 2) (after b8 (hdS 2)) (freeRegs slots) = true ∧
    (after b8 (hdS 2)).mem = [] := by decide +kernel
public theorem b9_keeps : keepsRegs regsS (after b9 regsS) (freeRegs slots) = true ∧
    (after b9 regsS).mem = [] := by decide +kernel
public theorem b10_keeps : keepsRegs frS (after b10 frS) (freeRegs slots) = true ∧
    (after b10 frS).mem = [] := by decide +kernel
public theorem b11_keeps : keepsRegs frS (after b11 frS) (freeRegs slots) = true ∧
    (after b11 frS).mem = [] := by decide +kernel
public theorem b12_keeps : keepsRegs ldS (after b12 ldS) (freeRegs slots) = true ∧
    (after b12 ldS).mem = [] := by decide +kernel
public theorem b13_keeps : keepsRegs stS (after b13 stS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b13 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b14_keeps : keepsRegs frS (after b14 frS) (freeRegs slots) = true ∧
    (after b14 frS).mem = [] := by decide +kernel
public theorem b15_keeps : keepsRegs (hdS 3) (after b15 (hdS 3)) (freeRegs slots) = true ∧
    (after b15 (hdS 3)).mem = [] := by decide +kernel
public theorem b16_keeps : keepsRegs regsS (after b16 regsS) (freeRegs slots) = true ∧
    (after b16 regsS).mem = [] := by decide +kernel
public theorem b17_keeps : keepsRegs frS (after b17 frS) (freeRegs slots) = true ∧
    (after b17 frS).mem = [] := by decide +kernel
public theorem b18_keeps : keepsRegs frS (after b18 frS) (freeRegs slots) = true ∧
    (after b18 frS).mem = [] := by decide +kernel
public theorem b19_keeps : keepsRegs ldS (after b19 ldS) (freeRegs slots) = true ∧
    (after b19 ldS).mem = [] := by decide +kernel
public theorem b20_keeps : keepsRegs stS (after b20 stS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b20 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b21_keeps : keepsRegs frS (after b21 frS) (freeRegs slots) = true ∧
    (after b21 frS).mem = [] := by decide +kernel
public theorem b22_keeps : keepsRegs (hdS 4) (after b22 (hdS 4)) (freeRegs slots) = true ∧
    (after b22 (hdS 4)).mem = [] := by decide +kernel
public theorem b23_keeps : keepsRegs regsS (after b23 regsS) (freeRegs slots) = true ∧
    (after b23 regsS).mem = [] := by decide +kernel
public theorem b24_keeps : keepsRegs frS (after b24 frS) (freeRegs slots) = true ∧
    (after b24 frS).mem = [] := by decide +kernel
public theorem b25_keeps : keepsRegs frS (after b25 frS) (freeRegs slots) = true ∧
    (after b25 frS).mem = [] := by decide +kernel
public theorem b26_keeps : keepsRegs ldS (after b26 ldS) (freeRegs slots) = true ∧
    (after b26 ldS).mem = [] := by decide +kernel
public theorem b27_keeps : keepsRegs stS (after b27 stS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b27 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b28_keeps : keepsRegs frS (after b28 frS) (freeRegs slots) = true ∧
    (after b28 frS).mem = [] := by decide +kernel
public theorem b29_keeps : keepsRegs (hdS 5) (after b29 (hdS 5)) (freeRegs slots) = true ∧
    (after b29 (hdS 5)).mem = [] := by decide +kernel
public theorem b30_keeps : keepsRegs regsS (after b30 regsS) (freeRegs slots) = true ∧
    (after b30 regsS).mem = [] := by decide +kernel
public theorem b31_keeps : keepsRegs frS (after b31 frS) (freeRegs slots) = true ∧
    (after b31 frS).mem = [] := by decide +kernel
public theorem b32_keeps : keepsRegs frS (after b32 frS) (freeRegs slots) = true ∧
    (after b32 frS).mem = [] := by decide +kernel
public theorem b33_keeps : keepsRegs ldS (after b33 ldS) (freeRegs slots) = true ∧
    (after b33 ldS).mem = [] := by decide +kernel
public theorem b34_keeps : keepsRegs stS (after b34 stS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b34 stS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b35_keeps : keepsRegs frS (after b35 frS) (freeRegs slots) = true ∧
    (after b35 frS).mem = [] := by decide +kernel
public theorem b36_keeps : keepsRegs (hdS 6) (after b36 (hdS 6)) (freeRegs slots) = true ∧
    (after b36 (hdS 6)).mem = [] := by decide +kernel
public theorem b37_keeps : keepsRegs regsS (after b37 regsS) (freeRegs slots) = true ∧
    (after b37 regsS).mem = [] := by decide +kernel
public theorem b38_keeps : keepsRegs frS (after b38 frS) (freeRegs slots) = true ∧
    (after b38 frS).mem = [] := by decide +kernel
public theorem b39_keeps : keepsRegs frS (after b39 frS) (freeRegs slots) = true ∧
    (after b39 frS).mem = [] := by decide +kernel
public theorem b40_keeps : keepsRegs ldS6 (after b40 ldS6) (freeRegs slots) = true ∧
    (after b40 ldS6).mem = [] := by decide +kernel
public theorem b41_keeps : keepsRegs stS6 (after b41 stS6) (freeRegs slots) = true ∧
    ∀ w ∈ (after b41 stS6).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
public theorem b42_keeps : keepsRegs regsS (after b42 regsS) (freeRegs slots) = true ∧
    (after b42 regsS).mem = [] := by decide +kernel
public theorem b43_keeps : keepsRegs regsS (after b43 regsS) (freeRegs slots) = true ∧
    (after b43 regsS).mem = [] := by decide +kernel
public theorem b44_restores : restores slots 128 (after b44 exitS) = true ∧
    (after b44 exitS).mem = [] := by decide +kernel

end NativeRustcVmArm.Whir.FoldRow
