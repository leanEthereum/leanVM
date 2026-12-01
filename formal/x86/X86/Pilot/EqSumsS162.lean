module

public import X86.Pilot.EqSumsXorKit
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the XOR loop

`s162Ok`: walk `w162` XORs block `b`'s slot `u` into the sums' slot `u`; then the next slot (`u + 1 < cols`), or after
the last `free(ps b)` (its capacity `cols`, not zero: the skips refuted) and `A180`. The other leaves (the vector's
end before the sums', a zero capacity) are refuted.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [AllocModel]

/-- A part of a block allocated since the entry: mapped, not wrapping, apart from the frame. -/
theorem blk_part {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {p : BitVec 64} {n o k : Nat}
    (hb : Bk m d p n) (hk : 0 < k) (hok : o + k ≤ n) :
    Mapped d (p + n64 o) k ∧ NoWrap (p + n64 o) k ∧ (p + n64 o).toNat = p.toNat + o ∧
      ((p + n64 o).toNat + k ≤ (B m).toNat ∨ (B m).toNat + 336 ≤ (p + n64 o).toNat) := by
  have pnw := hb.fresh.1
  unfold NoWrap at pnw
  have e1 : (p + n64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hF0 := frameM hs (Kept.refl m.dmem)
  have aB : Apart p n (B m) 336 := AllocZeroed.fresh_apart hb.fresh (by omega) hF0.1 (by decide) hF0.2
  unfold Apart at aB
  exact ⟨hb.fresh.2.2.1.shift hok, by unfold NoWrap; rw [e1]; omega, e1, by rw [e1]; omega⟩

end

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
