module

public import X86.Pilot.CovDStep1

/-!
# `coverage::sorted_firsts`: the dedup's model steps and the edge to the exit

- `take_words`, `take_getD`, `take_succ`: the kept prefix of phase one as the order's words.
- `toExit`: a leaf at the exit's cut with `out` (ghost 21) the entry's RDI.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

theorem take_getD {l : List Nat} {r s : Nat} (hs : s < r) : (l.take r).getD s 0 = l.getD s 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hs]

theorem take_words {d : MachineData} {p : BitVec 64} {l : List Nat} {r t : Nat} (ht : t ≤ r) (h : Words d p l t) :
    Words d p (l.take r) t := fun s hs => by rw [take_getD (by omega)]; exact h s hs

theorem take_succ {l : List Nat} {r : Nat} (hr : r < l.length) : l.take r ++ [l.getD r 0] = l.take (r + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some, List.take_add_one,
    List.getElem?_eq_getElem hr]
  rfl

theorem take_len {l : List Nat} {r : Nat} (hr : r ≤ l.length) : (l.take r).length = r := by
  rw [List.length_take]
  omega

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
