module

public import NativeRustcArm.WotsLeaf.ChainStepExec
public meta import NativeRustcArm.WotsLeaf.ChainStepExec

/-!
# The hash step's symbolic states, from the head to the first `memcpy` (AArch64)

`stL extra n`: the step's state when the length cell at `F + 840` holds `n`. `b9` absorbs the seed
into the buffer, `b12`, `b14` and `b15` set up the copy of the address, `b16` calls `memcpy`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The step's state when the hasher's length cell holds `n`. -/
def stL (extra : List (XReg × Sym)) (n : Nat) : SState :=
  { stS extra with mem := [⟨0, 840, 8, .lit n⟩] }

/-- The state at `b9`. -/
def s9 : SState := stL [] 0

end

set_option Elab.async false

sym_block run_b9 := exec b9 s9
sym_block run_b12 := exec b12 (after b9 s9)
sym_block run_b14 := exec b14 (after b12 (after b9 s9))
sym_block run_b15 := exec b15 (after b14 (after b12 (after b9 s9)))
sym_block run_b16 := exec b16 (after b15 (after b14 (after b12 (after b9 s9))))

public theorem b9_label : label_9Offset = b12Offset := by decide
public theorem b12_label : label_11Offset = b14Offset := by decide

/-- The state at the first `memcpy`. -/
@[expose] public def s16 : SState := after b16 (after b15 (after b14 (after b12 (after b9 s9))))

public theorem b9_cov : covers s16.mem 0 704 8 (.load 1 0 8) = true ∧
    covers s16.mem 0 712 8 (.load 1 8 8) = true ∧
    covers s16.mem 0 720 2 (.load 1 16 2) = true ∧
    covers s16.mem 0 840 8 (.lit 18) = true := by
  decide +kernel

public theorem b16_mem : ∀ w ∈ s16.mem,
    w.r = 0 ∧ 704 ≤ w.off ∧ w.off + w.n ≤ 848 := by
  decide +kernel

public theorem b16_keeps : KeepsS s16 := by decide +kernel

public theorem b16_regs : s16.reg .X0 = some (.ptr 0 722) ∧
    s16.reg .X1 = some (.ptr 0 3184) ∧
    s16.reg .X2 = some (.lit 22) ∧
    s16.reg .X21 = some (.lit 22) ∧
    s16.reg .X23 = some (.ptr 0 3184) ∧
    s16.reg .X24 = some (.lit 22) ∧
    s16.reg .X25 = some (.lit 18) ∧
    s16.reg .X28 =
      some (.bin .add .W64 (.reg .X28) (.lit 1)) ∧
    s16.sp = .ptr 0 0 := by
  decide +kernel

end NativeRustcArm.WotsLeaf
