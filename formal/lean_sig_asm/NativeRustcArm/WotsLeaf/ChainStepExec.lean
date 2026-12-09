module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Exec

/-!
# The hash step's symbolic states (AArch64)

The blocks of the step run by the executor from the states between its calls: `stS`, the frame
and the seed with the registers every block keeps; the head `b8` up to `memset`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The registers every block of the step keeps. -/
def knS : List (XReg × Sym) :=
  [(.X20, .ptr 1 0), (.X22, .ptr 0 704), (.X26, .ptr 0 3184), (.X27, .lit 136), (.X29, .ptr 0 3552)]

/-- The step's state: the frame (region 0), the seed (1), `knS` and `extra`. -/
def stS (extra : List (XReg × Sym)) : SState :=
  init [(3648, true), (18, false)] (.ptr 0 0) (extra ++ knS)

/-- A state that keeps `knS` and SP. -/
def KeepsS (S : SState) : Prop :=
  S.reg .X20 = some (.ptr 1 0) ∧ S.reg .X22 = some (.ptr 0 704) ∧ S.reg .X26 = some (.ptr 0 3184) ∧
    S.reg .X27 = some (.lit 136) ∧ S.reg .X29 = some (.ptr 0 3552) ∧ S.sp = .ptr 0 0 ∧
    S.reg .X19 = some (.reg .X19)

instance (S : SState) : Decidable (KeepsS S) := inferInstanceAs (Decidable (_ ∧ _))

/-- The state at `b8`. -/
def s8 : SState := stS []

end

set_option Elab.async false

sym_block run_b8 := exec b8 s8

public theorem b8_mem : ∀ w ∈ (after b8 s8).mem, w.r = 0 ∧ 3152 ≤ w.off ∧ w.off + w.n ≤ 3206 := by
  decide +kernel

public theorem b8_regs : (after b8 s8).reg .X0 = some (.ptr 0 504) ∧
    (after b8 s8).reg .X1 = some (.lit 0) ∧ (after b8 s8).reg .X2 = some (.lit 344) ∧
    (after b8 s8).reg .X20 = some (.ptr 1 0) ∧ (after b8 s8).reg .X22 = some (.ptr 0 704) ∧
    (after b8 s8).reg .X26 = some (.ptr 0 3184) ∧ (after b8 s8).reg .X27 = some (.lit 136) ∧
    (after b8 s8).reg .X28 = some (.reg .X28) ∧ (after b8 s8).reg .X29 = some (.ptr 0 3552) ∧
    (after b8 s8).sp = .ptr 0 0 := by
  decide +kernel

public theorem b8_keeps : KeepsS (after b8 s8) := by decide +kernel

public theorem b8_cov : covers (after b8 s8).mem 0 3152 8 (.load 0 3128 8) = true ∧
    covers (after b8 s8).mem 0 3160 8 (.load 0 3136 8) = true ∧
    covers (after b8 s8).mem 0 3168 2 (.load 0 3144 2) = true ∧
    covers (after b8 s8).mem 0 3184 1 (.load 0 416 4) = true ∧
    covers (after b8 s8).mem 0 3185 8 (.load 0 408 8) = true ∧
    covers (after b8 s8).mem 0 3193 1 (.lit 0) = true ∧
    covers (after b8 s8).mem 0 3194 4 (.load 0 400 4) = true ∧
    covers (after b8 s8).mem 0 3198 4 (.load 0 424 4) = true ∧
    covers (after b8 s8).mem 0 3202 4 (.un .rev .W32 (.reg .X28)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
