module

public import X86.Pilot.CovPassKit

/-!
# `coverage::sorted_firsts`: a pass's head

`step46`: from 46 the walk starts block 0 (`c64`, `lo = 0`) with `(n - 1 + 2 w) / (2 w)` blocks (`blocks`), at least
one, so the leaves that skip the pass are refuted.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

/-- The block count as the binary computes it, `w = 2 ^ kk`. -/
theorem blocks_val {n31 w : BitVec 64} {n kk : Nat} (h31 : n31.toNat + 1 = n) (hw : w.toNat = 2 ^ kk)
    (hlt : 2 ^ kk < n) (hn : n < 2 ^ 57) :
    (BinOp.apply .shr .W64 (BinOp.apply .add .W64 n31 (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2)))
      (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 w w))).toNat = blocks n w.toNat := by
  have hk : kk < 57 := by
    rcases Nat.lt_or_ge kk 57 with h | h
    · exact h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      omega
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have hm : (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2)).toNat = w.toNat * 2 :=
    mul_toNat (by rw [h2]; omega)
  have ha : (BinOp.apply .add .W64 n31 (BinOp.apply .mul .W64 w (BitVec.ofNat 64 2))).toNat =
      n31.toNat + w.toNat * 2 := by
    rw [add_toNat (by rw [hm]; omega), hm]
  have ht := tz_toNat hw (by omega)
  rw [shr_toNat (by rw [ht]; omega), ha, ht, Nat.pow_succ, ← hw]
  unfold blocks
  rw [show n - 1 + 2 * w.toNat = n31.toNat + w.toNat * 2 by omega, Nat.mul_comm 2]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
