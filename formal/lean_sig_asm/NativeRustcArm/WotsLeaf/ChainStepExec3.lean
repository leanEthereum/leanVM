module

public import NativeRustcArm.WotsLeaf.ChainStepExec2
public meta import NativeRustcArm.WotsLeaf.ChainStepExec2

/-!
# The hash step's symbolic states, the value and the state copy (AArch64)

After the address is in the buffer: `b17` to `b24` set up and call `memcpy` of the value
(`s17`); `b25`, `b21` and `b28` call `memcpy` that copies the state (`s25`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The state at `b17`: the length cell holds 18, `X21` to `X25` as the address copy leaves them. -/
def s17 : SState :=
  stL [(.X21, .lit 22), (.X23, .ptr 0 3184), (.X24, .lit 22), (.X25, .lit 18)] 18

/-- The state at `b25`: the length cell holds 40, the value copied. -/
def s25 : SState :=
  stL [(.X21, .lit 18), (.X23, .ptr 0 3152), (.X24, .lit 18), (.X25, .lit 40)] 40

end

set_option Elab.async false

sym_block run_b17 := exec b17 s17
sym_block run_b13 := exec b13 (after b17 s17)
sym_block run_b20 := exec b20 (after b13 (after b17 s17))
sym_block run_b22 := exec b22 (after b20 (after b13 (after b17 s17)))
sym_block run_b23 := exec b23 (after b22 (after b20 (after b13 (after b17 s17))))
sym_block run_b24 := exec b24 (after b23 (after b22 (after b20 (after b13 (after b17 s17)))))

sym_block run_b25 := exec b25 s25
sym_block run_b21 := exec b21 (after b25 s25)
sym_block run_b28 := exec b28 (after b21 (after b25 s25))

/-- The state at the second `memcpy`. -/
@[expose] public def s24 : SState :=
  after b24 (after b23 (after b22 (after b20 (after b13 (after b17 s17)))))

/-- The state at the third `memcpy`. -/
@[expose] public def s28 : SState := after b28 (after b21 (after b25 s25))

public theorem b17_label : label_10Offset = b13Offset ∧ label_15Offset = b20Offset ∧
    label_17Offset = b22Offset ∧ label_16Offset = b21Offset ∧ label_21Offset = b28Offset := by
  decide

public theorem b24_mem : ∀ w ∈ s24.mem, w.r = 0 ∧ 840 ≤ w.off ∧ w.off + w.n ≤ 848 := by
  decide +kernel

public theorem b24_keeps : KeepsS s24 := by decide +kernel

public theorem b24_regs : s24.reg .X0 = some (.ptr 0 744) ∧ s24.reg .X1 = some (.ptr 0 3152) ∧
    s24.reg .X2 = some (.lit 18) ∧ s24.reg .X21 = some (.lit 18) ∧ s24.reg .X23 = some (.ptr 0 3152) ∧
    s24.reg .X24 = some (.lit 18) ∧ s24.reg .X25 = some (.lit 40) := by
  decide +kernel

public theorem b24_cov : covers s24.mem 0 840 8 (.lit 40) = true := by decide +kernel

public theorem b28_mem : ∀ w ∈ s28.mem, w.r = 0 ∧ 840 ≤ w.off ∧ w.off + w.n ≤ 848 := by
  decide +kernel

public theorem b28_keeps : KeepsS s28 := by decide +kernel

public theorem b28_regs : s28.reg .X0 = some (.ptr 0 3208) ∧ s28.reg .X1 = some (.ptr 0 504) ∧
    s28.reg .X2 = some (.lit 200) ∧ s28.reg .X21 = some (.lit 0) ∧ s28.reg .X24 = some (.lit 18) ∧
    s28.reg .X25 = some (.lit 58) := by
  decide +kernel

public theorem b28_cov : covers s28.mem 0 840 8 (.lit 58) = true := by decide +kernel

end NativeRustcArm.WotsLeaf
