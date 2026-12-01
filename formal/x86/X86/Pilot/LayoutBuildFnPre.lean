module

public import X86.Pilot.LayoutBuildFnTail

/-!
# `cpu::layout::build`: `n_log`, the checks and the slots' buffer (`FinPreOk`)

`wF0` from `At127`: the three checks refuted (`n_log ≤ 57`, `1 << n_log ≥ nrows`, `q_keccak`'s window `50 << n_log`
long), `held ≥ 1` (so the `held = 0` leaf too), `malloc(24 held)` (`BodyF.malloc`), `At761`, then `fnTail`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildFnWalks X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

theorem trT : ∀ v : Fin 49, (!CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v.val))
    (BitVec.ofNat 64 64)) = false := by decide +kernel

theorem mulFn (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.LayoutBuild
