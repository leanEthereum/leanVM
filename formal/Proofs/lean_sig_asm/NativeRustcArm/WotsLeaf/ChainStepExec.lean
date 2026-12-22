module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Exec
public meta import NativeRustcArm.WotsLeaf.Exec

/-!
# The hash step's symbolic states (AArch64)

The blocks of the step run by the executor from the states between its calls: `stS`, the frame
and the seed (whose address is in `X20`) with the registers every block keeps; the head `b6` up to
`memset`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The registers every block of the step keeps. -/
def knS : List (XReg × Sym) :=
  [(.X20, .ptr 1 0), (.X22, .ptr 0 384), (.X26, .ptr 0 1872), (.X27, .lit 136), (.X29, .ptr 0 2240)]

/-- The step's state: the frame (region 0), the seed (1), `knS` and `extra`. -/
def stS (extra : List (XReg × Sym)) : SState :=
  init [(2336, true), (20, false)] (.ptr 0 0) (extra ++ knS)

/-- A state that keeps `knS` and SP. -/
def KeepsS (S : SState) : Prop :=
  S.reg .X20 = some (.ptr 1 0) ∧ S.reg .X22 = some (.ptr 0 384) ∧ S.reg .X26 = some (.ptr 0 1872) ∧
    S.reg .X27 = some (.lit 136) ∧ S.reg .X29 = some (.ptr 0 2240) ∧ S.sp = .ptr 0 0

instance (S : SState) : Decidable (KeepsS S) := inferInstanceAs (Decidable (_ ∧ _))

/-- The state at `b6`. -/
def s6 : SState := stS []

end

set_option Elab.async false

sym_block run_b6 := exec b6 s6

public theorem b6_mem : ∀ w ∈ (after b6 s6).mem, w.r = 0 ∧ 1840 ≤ w.off ∧ w.off + w.n ≤ 1894 := by
  native_decide

public theorem b6_regs : (after b6 s6).reg .X0 = some (.ptr 0 184) ∧
    (after b6 s6).reg .X1 = some (.lit 0) ∧ (after b6 s6).reg .X2 = some (.lit 344) ∧
    (after b6 s6).reg .X19 = some (.reg .X19) ∧ (after b6 s6).reg .X28 = some (.reg .X28) := by
  native_decide

public theorem b6_keeps : KeepsS (after b6 s6) := by native_decide

public theorem b6_cov : covers (after b6 s6).mem 0 1840 8 (.load 0 1816 8) = true ∧
    covers (after b6 s6).mem 0 1848 8 (.load 0 1824 8) = true ∧
    covers (after b6 s6).mem 0 1856 4 (.load 0 1832 4) = true ∧
    covers (after b6 s6).mem 0 1872 1 (.load 0 132 4) = true ∧
    covers (after b6 s6).mem 0 1873 8 (.load 0 120 8) = true ∧
    covers (after b6 s6).mem 0 1881 1 (.lit 0) = true ∧
    covers (after b6 s6).mem 0 1882 4 (.load 0 116 4) = true ∧
    covers (after b6 s6).mem 0 1886 4 (.load 0 136 4) = true ∧
    covers (after b6 s6).mem 0 1890 4 (.un .rev .W32 (.reg .X28)) = true := by
  native_decide

end NativeRustcArm.WotsLeaf
