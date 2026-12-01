module

public import X86.Auto.FRPw

/-!
# `fold_reduce` for `find_first`: the items are local to their slot
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce

@[expose] public section

theorem ItP_loc {dm : DataMem} {p : BitVec 64} {n nbk b : Nat} {dd dd' : DataMem} {a : BitVec 64}
    (h : ∀ j < 16, dd'.get? (a + BitVec.ofNat 64 j) = dd.get? (a + BitVec.ofNat 64 j)) :
    ItP dm p n nbk b dd a → ItP dm p n nbk b dd' a := by
  have e1 : word dd' a = word dd a := word_congr fun i hi => h i (by omega)
  have e2 : word dd' (a + BitVec.ofNat 64 8) = word dd (a + BitVec.ofNat 64 8) :=
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (8 + i) (by omega)
  unfold ItP
  rw [e1, e2]
  exact id

end

end X86.Auto.FR
