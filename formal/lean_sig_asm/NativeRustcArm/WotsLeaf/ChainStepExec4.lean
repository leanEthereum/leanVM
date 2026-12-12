module

public import NativeRustcArm.WotsLeaf.ChainStepExec3
public import NativeRustcArm.InlineTh.Final
public meta import NativeRustcArm.WotsLeaf.ChainStepExec3

/-!
# The hash step's symbolic states, the block and the final absorb (AArch64)

`b27` and `b28` clear the 136-byte block at `F + 1792` and call `memcpy` of the buffer into it
(`s28`); `b29` copies the block's padding in and absorbs it into the state copy, then calls
`keccak_f` (`s29`); `b30` copies the digest to `F + 1512` (`s30`) and `b31` jumps back to `b3`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The state at `b27`: the buffer holds 58 bytes. -/
def s27 : SState := stS [(.X24, .lit 58)]

/-- The state at `b30`. -/
def s30 : SState := stS []

end

set_option Elab.async false

sym_block run_b27 := exec b27 s27
sym_block run_b28 := exec b28 (after b27 s27)
sym_block run_b29 := exec b29 s27
sym_block run_b30 := exec b30 s30
sym_block run_b31s := exec b31 (after b30 s30)

/-- The state at the last `memcpy`. -/
@[expose] public def s28 : SState := after b28 (after b27 s27)

/-- The state at `keccak_f`. -/
@[expose] public def s29 : SState := after b29 s27

public theorem b27_label : label_25Offset = b42Offset ∧ label_5Offset = b6Offset ∧
    label_2Offset = b3Offset := by decide

public theorem b28_mem : ∀ w ∈ s28.mem, w.r = 0 ∧ 1792 ≤ w.off ∧ w.off + w.n ≤ 1928 := by
  decide +kernel

public theorem b28_keeps : KeepsS s28 := by decide +kernel

public theorem b28_regs : s28.reg .X0 = some (.ptr 0 1792) ∧ s28.reg .X1 = some (.ptr 0 384) ∧
    s28.reg .X2 = some (.lit 58) ∧ s28.reg .X24 = some (.lit 58) := by
  decide +kernel

/-- The block's 136 bytes are zeroed. -/
public theorem b28_zeros : (List.range 136).all (fun i ↦ match findWrite 0 (1792 + i) s28.mem with
    | some (.lit 0, _) => true
    | _ => false) = true := by
  decide +kernel

public theorem b29_mem : ∀ w ∈ s29.mem, w.r = 0 ∧ 1592 ≤ w.off ∧ w.off + w.n ≤ 1928 := by
  decide +kernel

public theorem b29_keeps : KeepsS s29 := by decide +kernel

public theorem b29_reg0 : s29.reg .X0 = some (.ptr 0 1592) := by decide +kernel

public theorem b29_final : NativeRustcArm.InlineTh.finalCheck s29.mem 0 1592 1792 58 = true := by
  decide +kernel

public theorem b30_mem : ∀ w ∈ (after b30 s30).mem, w.r = 0 ∧ 1512 ≤ w.off ∧ w.off + w.n ≤ 1928 := by
  decide +kernel

public theorem b30_keeps : KeepsS (after b30 s30) := by decide +kernel

public theorem b30_cov : covers (after b30 s30).mem 0 1512 8 (.load 0 1592 8) = true ∧
    covers (after b30 s30).mem 0 1520 8 (.load 0 1600 8) = true ∧
    covers (after b30 s30).mem 0 1528 2 (.un (.bytes 0 2) .W64 (.load 0 1608 8)) = true := by
  decide +kernel

public theorem b30_x19 : (after b30 s30).reg .X19 = some (.reg .X19) ∧
    (after b31 (after b30 s30)).reg .X19 = some (.reg .X19) := by decide +kernel

public theorem b31_keeps : KeepsS (after b31 (after b30 s30)) := by decide +kernel

public theorem b31_mem : ∀ w ∈ (after b31 (after b30 s30)).mem,
    w.r = 0 ∧ 1512 ≤ w.off ∧ w.off + w.n ≤ 1928 := by
  decide +kernel

public theorem b31_cov : covers (after b31 (after b30 s30)).mem 0 1512 8 (.load 0 1592 8) = true ∧
    covers (after b31 (after b30 s30)).mem 0 1520 8 (.load 0 1600 8) = true ∧
    covers (after b31 (after b30 s30)).mem 0 1528 2 (.un (.bytes 0 2) .W64 (.load 0 1608 8)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
