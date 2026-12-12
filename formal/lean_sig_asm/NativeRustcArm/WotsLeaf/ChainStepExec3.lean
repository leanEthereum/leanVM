module

public import NativeRustcArm.WotsLeaf.ChainStepExec2
public meta import NativeRustcArm.WotsLeaf.ChainStepExec2

/-!
# The hash step's symbolic states, the value and the state copy (AArch64)

After the address is in the buffer: `b15`, `b11`, `b18`, `b20`, `b21` and `b22` set up and call
`memcpy` of the value (`s15`); `b23`, `b19` and `b26` call `memcpy` that copies the state
(`s23`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The state at `b15`: the length cell holds 18, `X20` and `X23` to `X25` as the address copy leaves
them. -/
def s15 : SState :=
  stL [(.X20, .lit 22), (.X23, .ptr 0 1568), (.X24, .lit 18), (.X25, .lit 22)] 18

/-- The state at `b23`: the length cell holds 40, the value copied. -/
def s23 : SState :=
  stL [(.X20, .lit 18), (.X23, .ptr 0 1536), (.X24, .lit 40), (.X25, .lit 18)] 40

end

set_option Elab.async false

sym_block run_b15 := exec b15 s15
sym_block run_b11 := exec b11 (after b15 s15)
sym_block run_b18 := exec b18 (after b11 (after b15 s15))
sym_block run_b20 := exec b20 (after b18 (after b11 (after b15 s15)))
sym_block run_b21 := exec b21 (after b20 (after b18 (after b11 (after b15 s15))))
sym_block run_b22 := exec b22 (after b21 (after b20 (after b18 (after b11 (after b15 s15)))))

sym_block run_b23 := exec b23 s23
sym_block run_b19 := exec b19 (after b23 s23)
sym_block run_b26 := exec b26 (after b19 (after b23 s23))

/-- The state at the second `memcpy`. -/
@[expose] public def s22 : SState :=
  after b22 (after b21 (after b20 (after b18 (after b11 (after b15 s15)))))

/-- The state at the third `memcpy`. -/
@[expose] public def s26 : SState := after b26 (after b19 (after b23 s23))

public theorem b15_label : label_8Offset = b11Offset ∧ label_13Offset = b18Offset ∧
    label_15Offset = b20Offset ∧ label_14Offset = b19Offset ∧ label_19Offset = b26Offset := by
  decide

public theorem b22_mem : ∀ w ∈ s22.mem, w.r = 0 ∧ 520 ≤ w.off ∧ w.off + w.n ≤ 528 := by
  decide +kernel

public theorem b22_keeps : KeepsS s22 := by decide +kernel

public theorem b22_regs : s22.reg .X0 = some (.ptr 0 424) ∧ s22.reg .X1 = some (.ptr 0 1536) ∧
    s22.reg .X2 = some (.lit 18) ∧ s22.reg .X20 = some (.lit 18) ∧ s22.reg .X23 = some (.ptr 0 1536) ∧
    s22.reg .X24 = some (.lit 40) ∧ s22.reg .X25 = some (.lit 18) := by
  decide +kernel

public theorem b22_cov : covers s22.mem 0 520 8 (.lit 40) = true := by decide +kernel

public theorem b26_mem : ∀ w ∈ s26.mem, w.r = 0 ∧ 520 ≤ w.off ∧ w.off + w.n ≤ 528 := by
  decide +kernel

public theorem b26_keeps : KeepsS s26 := by decide +kernel

public theorem b26_regs : s26.reg .X0 = some (.ptr 0 1592) ∧ s26.reg .X1 = some (.ptr 0 184) ∧
    s26.reg .X2 = some (.lit 200) ∧ s26.reg .X20 = some (.lit 0) ∧ s26.reg .X24 = some (.lit 58) ∧
    s26.reg .X25 = some (.lit 18) := by
  decide +kernel

public theorem b26_cov : covers s26.mem 0 520 8 (.lit 58) = true := by decide +kernel

end NativeRustcArm.WotsLeaf
