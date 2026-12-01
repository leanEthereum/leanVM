module

public import X86.Pilot.EqSumsS142
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: a block's header

`s152Ok`: walk `w152` over block `b`'s header (its length `cols`, not zero: the three other paths refuted) to the XOR
loop's head, slot 0. `hdrEnv`: the walks' environment with the header as region 1.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- Slot `b`'s header: mapped, not wrapping, apart from the frame. -/
theorem hdr_ok {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem} {lo hi a : BitVec 64}
    (hab : Ab m d lo hi a) {b : Nat} (hb : b < bk m) :
    Mapped d (sa a b) 24 ∧ NoWrap (sa a b) 24 ∧ (sa a b).toNat = a.toNat + 24 * b ∧
      ((sa a b).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 336 ≤ (sa a b).toNat) := by
  have anw := hab.blk.fresh.1
  unfold NoWrap at anw
  have e1 : (sa a b).toNat = a.toNat + 24 * b := toNat_add_ofNat _ _ (by omega)
  have hF0 := frameM hpre.stk (Kept.refl m.dmem)
  have aB : Apart a (24 * bk m) (B m) 336 :=
    AllocZeroed.fresh_apart hab.blk.fresh (by have := bk_pos m; omega) hF0.1 (by decide) hF0.2
  unfold Apart at aB
  refine ⟨hab.blk.fresh.2.2.1.shift (by omega), by unfold NoWrap; rw [e1]; omega, e1, by rw [e1]; omega⟩

end

end

end X86.Pilot.EqSums
