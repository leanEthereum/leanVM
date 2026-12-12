module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Exec

/-!
# The hash step's symbolic states (AArch64)

The blocks of the step run by the executor from the states between its calls: `stS`, the frame
and the seed (through the pointer in the frame at 136) with the registers every block keeps; the
head `b6` up to `memset`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The registers every block of the step keeps. -/
def knS : List (XReg × Sym) :=
  [(.X21, .lit 136), (.X22, .ptr 0 384), (.X26, .ptr 0 832), (.X27, .ptr 0 184), (.X28, .ptr 0 1568),
    (.X29, .ptr 0 1936)]

/-- The step's state: the frame (region 0), the seed (1), `knS` and `extra`. -/
def stS (extra : List (XReg × Sym)) : SState :=
  init [(2032, true), (18, false)] (.ptr 0 0) (extra ++ knS) [] [] [(.load 0 136 8, 1, 0)]

/-- A state that keeps `knS` and SP. -/
def KeepsS (S : SState) : Prop :=
  S.reg .X21 = some (.lit 136) ∧ S.reg .X22 = some (.ptr 0 384) ∧ S.reg .X26 = some (.ptr 0 832) ∧
    S.reg .X27 = some (.ptr 0 184) ∧ S.reg .X28 = some (.ptr 0 1568) ∧
    S.reg .X29 = some (.ptr 0 1936) ∧ S.sp = .ptr 0 0

instance (S : SState) : Decidable (KeepsS S) := inferInstanceAs (Decidable (_ ∧ _))

/-- The state at `b6`. -/
def s6 : SState := stS []

end

set_option Elab.async false

sym_block run_b6 := exec b6 s6

public theorem b6_mem : ∀ w ∈ (after b6 s6).mem, w.r = 0 ∧ 1536 ≤ w.off ∧ w.off + w.n ≤ 1590 := by
  decide +kernel

public theorem b6_regs : (after b6 s6).reg .X0 = some (.ptr 0 184) ∧
    (after b6 s6).reg .X1 = some (.lit 0) ∧ (after b6 s6).reg .X2 = some (.lit 344) ∧
    (after b6 s6).reg .X19 = some (.reg .X19) := by
  decide +kernel

public theorem b6_keeps : KeepsS (after b6 s6) := by decide +kernel

public theorem b6_cov : covers (after b6 s6).mem 0 1536 8 (.load 0 1512 8) = true ∧
    covers (after b6 s6).mem 0 1544 8 (.load 0 1520 8) = true ∧
    covers (after b6 s6).mem 0 1552 2 (.load 0 1528 2) = true ∧
    covers (after b6 s6).mem 0 1568 1 (.load 0 124 4) = true ∧
    covers (after b6 s6).mem 0 1569 8 (.load 0 112 8) = true ∧
    covers (after b6 s6).mem 0 1577 1 (.lit 0) = true ∧
    covers (after b6 s6).mem 0 1578 4 (.load 0 108 4) = true ∧
    covers (after b6 s6).mem 0 1582 4 (.load 0 128 4) = true ∧
    covers (after b6 s6).mem 0 1586 4 (.un .rev .W32 (.reg .X19)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
