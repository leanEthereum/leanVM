module

public import X86.Auto.CallV

/-! Frozen tests: `bv_lin`, `sep_c` (several callee cells in one frame cell, a common tail, a read-only cell). -/

namespace X86.Auto.Tests.CallVT

open X86 X86.Auto.V X86.Alloc X86.AllocModel

section
variable [AllocModel]

example {r : BitVec 64} {s : Nat} (h : s + 100 ≤ r.toNat) (_hn : NoWrap (r - BitVec.ofNat 64 (s + 100)) (s + 108)) :
    Wi (r - BitVec.ofNat 64 64, 16) (r - BitVec.ofNat 64 (s + 100), s + 108) := by
  bv_lin [h]

/-- Three callee cells in one frame cell, a heap cell, a tail, a read-only table. -/
example {d : DataMem} {r p t : BitVec 64} {T : List Rng} {s : Nat} (h : s + 100 ≤ r.toNat)
    (hS : Sep d ([(r - BitVec.ofNat 64 (s + 100), s + 108), (p, 64)] ++ T) [(t, 32)]) :
    Sep d ([(r - BitVec.ofNat 64 (s + 100), s), (r - BitVec.ofNat 64 96, 16), (p + BitVec.ofNat 64 8, 8),
      (r - BitVec.ofNat 64 64, 8)] ++ T) [(t + BitVec.ofNat 64 16, 16)] := by
  sep_c hS facts [h]

/-- No tail, a register equation rewritten first. -/
example {d : DataMem} {r q : BitVec 64} (hq : q = r - BitVec.ofNat 64 40) (h : 100 ≤ r.toNat)
    (hS : Sep d [(r - BitVec.ofNat 64 100, 108)] []) : Sep d [(q, 8), (q + BitVec.ofNat 64 8, 8)] [] := by
  sep_c hS [hq] facts [h]

end

end X86.Auto.Tests.CallVT
