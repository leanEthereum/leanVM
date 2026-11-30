module

public import X86.Pilot.FvPGuestCuts

/-!
# `leanvm_fv_prove`'s guest: `HintsAt`'s decode clause kept

`dec_keep`: the groups' elements and every `Drop_4` block kept, the vector's pointer kept.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (SameB same_off ptrOf)
open X86.Pilot.Drop5 (same_word)
open X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel]

/-- **The decode clause kept**: the elements' bytes and every `Drop_4` block kept, the pointer kept. -/
theorem dec_keep {d d' : DataMem} {v : BitVec 64} {hs : List (Nat × List HintV)} (hh : HintsAt d v hs)
    (hp : ptrAt d' v = ptrAt d v) (hel : SameB d d' (ptrAt d v) (32 * hs.length))
    (hb : ∀ b ∈ Drop4.blks d (ptrAt d v) hs.length, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    HDec d' (ptrAt d' v) hs := by
  rw [hp]
  refine hdec_same hh.dec hh.good (fun g hg => (hh.inner g hg).2) (fun g hg => ?_) hb
  have hs32 : SameB d d' (Drop4.eAt (ptrAt d v) g) 32 := same_off hel (o := 32 * g) (by omega)
  have hv : SameB d d' (Drop4.vv (Drop4.eAt (ptrAt d v) g)) 24 := same_off hs32 (o := 8) (by omega)
  exact same_word hv (o := 8) (by omega)

end

end

end X86.Pilot.FvPH
