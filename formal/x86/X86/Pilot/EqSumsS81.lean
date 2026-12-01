module

public import X86.Pilot.EqSumsAlloc
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the slots' block

`s81Ok`: walk `w81` and `malloc(24 blocks)`, the block `a` apart from `lo` and `hi`. `s84Ok`: walk `w84`, the null
trap refuted, the slots' capacity stored, to 88.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

section
variable [AllocModel]

/-- A fresh block misses a table of frame words. -/
theorem fresh_offL {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n)
    (hBm : Mapped d (B m) 336) {l : List (Nat × BitVec 64)} (hl : l.all (fun q => decide (q.1 + 8 ≤ 336)) = true) :
    ∀ q ∈ l, ∀ j < 8, ¬InRange p n (B m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j) := fun q hq _ hj =>
  fresh_off hF hBm (of_decide_eq_true (List.all_eq_true.mp hl q hq)) hj

end

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
