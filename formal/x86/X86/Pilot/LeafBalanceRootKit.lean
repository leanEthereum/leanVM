module

public import X86.Pilot.LeafBalanceRootDefs
public import X86.Pilot.LeafBalanceDropKit

/-!
# `prove_balance`: a tree's root, the pieces between walks

`levKeep`: `Body`, the levels, the trees' fields and the owned blocks through a walk writing the frame away from what
they read. `pair_hi_lo`: a field element from its two words.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem pair_hi_lo (x : V) : pair (FieldPowers.hi x) (FieldPowers.lo x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, FieldPowers.hi, pair, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show 64 + (i - 64) = i by omega, show i - 64 < 64 by omega]

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The levels' blocks of the three trees. -/
def levsBlks (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range 3).flatMap fun t' => levBlks d (fa m (1728 + 24 * t'))

omit [XHostV] [AllocModel] in
theorem mem_levs {d : DataMem} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (hr : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ levsBlks d m :=
  List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hr⟩

end

end

end X86.Pilot.LeafBalanceRoot
