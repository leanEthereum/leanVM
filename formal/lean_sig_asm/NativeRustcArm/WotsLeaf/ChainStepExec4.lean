module

public import NativeRustcArm.WotsLeaf.ChainStepExec3
public import NativeRustcArm.InlineTh.Final
public meta import NativeRustcArm.WotsLeaf.ChainStepExec3

/-!
# The hash step's symbolic states, the block and the final absorb (AArch64)

`b29` and `b30` clear the 136-byte block at `F + 3408` and call `memcpy` of the buffer into it
(`s30`); `b31` copies the block's padding in and absorbs it into the state copy, then calls
`keccak_f` (`s31`); `b32` copies the digest to `F + 3128` (`s32`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The state at `b29`: the buffer holds 58 bytes. -/
def s29 : SState := stS [(.X25, .lit 58)]

/-- The state at `b32`. -/
def s32 : SState := stS []

end

set_option Elab.async false

sym_block run_b29 := exec b29 s29
sym_block run_b30 := exec b30 (after b29 s29)
sym_block run_b31 := exec b31 s29
sym_block run_b32 := exec b32 s32
sym_block run_b33 := exec b33 (after b32 s32)

/-- The state at the last `memcpy`. -/
@[expose] public def s30 : SState := after b30 (after b29 s29)

/-- The state at `keccak_f`. -/
@[expose] public def s31 : SState := after b31 s29

public theorem b30_label : label_4Offset = b5Offset ∧ label_7Offset = b8Offset := by decide

public theorem b30_mem : ∀ w ∈ s30.mem, w.r = 0 ∧ 3408 ≤ w.off ∧ w.off + w.n ≤ 3544 := by
  decide +kernel

public theorem b30_keeps : KeepsS s30 := by decide +kernel

public theorem b30_regs : s30.reg .X0 = some (.ptr 0 3408) ∧ s30.reg .X1 = some (.ptr 0 704) ∧
    s30.reg .X2 = some (.lit 58) ∧ s30.reg .X25 = some (.lit 58) := by
  decide +kernel

/-- The block's 136 bytes are zeroed. -/
public theorem b30_zeros : (List.range 136).all (fun i ↦ match findWrite 0 (3408 + i) s30.mem with
    | some (.lit 0, _) => true
    | _ => false) = true := by
  decide +kernel

public theorem b31_mem : ∀ w ∈ s31.mem, w.r = 0 ∧ 3208 ≤ w.off ∧ w.off + w.n ≤ 3544 := by
  decide +kernel

public theorem b31_keeps : KeepsS s31 := by decide +kernel

public theorem b31_reg0 : s31.reg .X0 = some (.ptr 0 3208) := by decide +kernel

public theorem b31_final : NativeRustcArm.InlineTh.finalCheck s31.mem 0 3208 3408 58 = true := by
  decide +kernel

public theorem b32_mem : ∀ w ∈ (after b32 s32).mem, w.r = 0 ∧ 3128 ≤ w.off ∧ w.off + w.n ≤ 3552 := by
  decide +kernel

public theorem b32_keeps : KeepsS (after b32 s32) ∧ (after b32 s32).reg .X28 = some (.reg .X28) := by
  decide +kernel

public theorem b32_cov : covers (after b32 s32).mem 0 3128 8 (.load 0 3208 8) = true ∧
    covers (after b32 s32).mem 0 3136 8 (.load 0 3216 8) = true ∧
    covers (after b32 s32).mem 0 3144 2 (.bin .and .W64 (.load 0 3224 8) (.lit 65535)) = true := by
  decide +kernel

public theorem b33_keeps : KeepsS (after b33 (after b32 s32)) ∧
    (after b33 (after b32 s32)).reg .X28 = some (.reg .X28) := by
  decide +kernel

public theorem b33_mem : ∀ w ∈ (after b33 (after b32 s32)).mem,
    w.r = 0 ∧ 3128 ≤ w.off ∧ w.off + w.n ≤ 3552 := by
  decide +kernel

public theorem b33_cov : covers (after b33 (after b32 s32)).mem 0 3128 8 (.load 0 3208 8) = true ∧
    covers (after b33 (after b32 s32)).mem 0 3136 8 (.load 0 3216 8) = true ∧
    covers (after b33 (after b32 s32)).mem 0 3144 2 (.bin .and .W64 (.load 0 3224 8) (.lit 65535)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
