module

public import NativeRustcArm.WotsLeaf.ChainStepExec
public meta import NativeRustcArm.WotsLeaf.ChainStepExec

/-!
# The hash step's symbolic states, from the head to the first `memcpy` (AArch64)

`stL extra n`: the step's state when the length cell at `F + 520` holds `n`. `b7` absorbs the seed
into the buffer, `b10`, `b12` and `b13` set up the copy of the address, `b14` calls `memcpy`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The step's state when the hasher's length cell holds `n`. -/
def stL (extra : List (XReg × Sym)) (n : Nat) : SState :=
  { stS extra with mem := [⟨0, 520, 8, .lit n⟩] }

/-- The state at `b7`. -/
def s7 : SState := stL [] 0

end

set_option Elab.async false

sym_block run_b7 := exec b7 s7
sym_block run_b10 := exec b10 (after b7 s7)
sym_block run_b12 := exec b12 (after b10 (after b7 s7))
sym_block run_b13 := exec b13 (after b12 (after b10 (after b7 s7)))
sym_block run_b14 := exec b14 (after b13 (after b12 (after b10 (after b7 s7))))

public theorem b7_label : label_7Offset = b10Offset ∧ label_9Offset = b12Offset := by native_decide

/-- The state at the first `memcpy`. -/
@[expose] public def s14 : SState := after b14 (after b13 (after b12 (after b10 (after b7 s7))))

public theorem b7_cov : covers s14.mem 0 384 8 (.load 1 0 8) = true ∧
    covers s14.mem 0 392 8 (.load 1 8 8) = true ∧
    covers s14.mem 0 400 4 (.load 1 16 4) = true ∧
    covers s14.mem 0 520 8 (.lit 20) = true := by
  native_decide

public theorem b14_mem : ∀ w ∈ s14.mem, w.r = 0 ∧ 384 ≤ w.off ∧ w.off + w.n ≤ 528 := by
  native_decide

public theorem b14_keeps : KeepsS s14 := by native_decide

public theorem b14_regs : s14.reg .X0 = some (.ptr 0 404) ∧
    s14.reg .X1 = some (.ptr 0 1872) ∧
    s14.reg .X2 = some (.lit 22) ∧
    s14.reg .X21 = some (.lit 22) ∧
    s14.reg .X23 = some (.ptr 0 1872) ∧
    s14.reg .X24 = some (.lit 22) ∧
    s14.reg .X25 = some (.lit 20) ∧
    s14.reg .X28 = some (.bin .add .W64 (.reg .X28) (.lit 1)) ∧
    s14.reg .X19 = some (.reg .X19) := by
  native_decide

end NativeRustcArm.WotsLeaf
