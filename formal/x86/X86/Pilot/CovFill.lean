module

public import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the fill loop, a turn

`turn`: from the head with `order[t] = t` below `i`, one turn writes `order[i] = i` and reaches the head again
(`At2H.next`: the element moved, its word in the heap range) or, at `i + 1 = n`, the call to `from_elem` with the
whole block filled.
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- The loop's facts: `i < n`, `8 n` a size, `order[t] = t` below `i`. -/
def Fill (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 19).toNat < (g Reg64.rdx.idx).toNat ∧ (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 ∧
    ∀ t < (g 19).toNat, word d.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t

/-- The block filled: `order[t] = t` below `n`. -/
def Filled (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∀ t < (g Reg64.rdx.idx).toNat, word st.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t

section
variable [XHostV] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)}

end

end

end X86.Pilot.CovFill
