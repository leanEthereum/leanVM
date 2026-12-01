module

public import X86.Pilot.EqSumsExitKit
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `free(slots)` and `free(lo)`

`s184Ok`: walk `w184` (the slots' capacity `blocks`, not zero: the skip refuted) to `free(a)`, then `A189`.
`s199Ok`: walk `w199` (`lo`'s capacity not zero) to `free(lo)`, then `A204`.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

section
variable [AllocModel]

/-- A block's bytes were not data memory at the entry. -/
theorem pinB {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Bk m d p n) :
    ∀ q, InRange p n q → m.dmem.get? q = none := fun q h => by
  obtain ⟨j, hj, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
  exact hb.none hj

omit [AllocModel] in
/-- The output's header through a change that misses it. -/
theorem Out.keep {m : MachineData} {d d' : DataMem} {s : BitVec 64} (h : Out m d s) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hx : ∀ j < 24, ¬X (outOf m + BitVec.ofNat 64 j)) : Out m d' s := by
  have h0 := word_keep hf hx (o := 0) (by decide)
  rw [add0] at h0
  exact ⟨h0.trans h.1, (word_keep hf hx (o := 8) (by decide)).trans h.2.1,
    (word_keep hf hx (o := 16) (by decide)).trans h.2.2⟩

end

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
