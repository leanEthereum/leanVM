module

public import X86.Pilot.EqSumsS152
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the combine loop's next block

`s180Ok`: walk `w180` (`rbx += 24`) to the next block's head, or past the last block to 184 with the sums done
(`sumV`).
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa
open X86.Pilot.NC39Model (xv)

@[expose] public section

/-- The next header is the slots' end iff `b` is the last block. -/
theorem sa_end {a : BitVec 64} {b n : Nat} (hb : b < n) (hn : n ≤ 128) :
    sa a (b + 1) = a + n64 (24 * n) ↔ b + 1 = n := by
  unfold sa n64
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have h1 : 24 * (b + 1) < 2 ^ 64 := by omega_only [hb, hn]
    have h2 : 24 * n < 2 ^ 64 := by omega_only [hn]
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    omega_only [this]
  · intro h
    rw [h]

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
