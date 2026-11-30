module

public import X86.Pilot.ToBytesInsMove2

/-!
# `write_phase`: the insertion

`insertOf`: `PSteps.insert` from `room` and `placeS`/`placeM`, given `LiveTop` (a live block ends below `2 ^ 64`:
`memmove`'s precondition asks the moved slice's end be an address, and the allocators' contracts give `NoWrap` only).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

section
variable [AllocModel] [XHost]

/-- A live block ends below `2 ^ 64`. -/
def LiveTop : Prop :=
  ∀ (d : DataMem) (q : BitVec 64) (n : Nat), live d q = some n → n ≠ 0 → q.toNat + n < 2 ^ 64

/-- **The insertion** of a new path into `distinct`. -/
theorem insertOf {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label X86.Code.F.Grow_one_23.sym) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    (hmv : Spec (Labels.label X86.Code.F.Memmove.sym) Memmove.Pre Memmove.Post) (htop : LiveTop)
    {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64) (pos : Nat) (st : MachineState)
    (hA : A161 k m p i c q pos st) :
    Eventually (stepX) (fun st' => ∃ c' q', A131 k m p (i + 1) c' q' st' ∨ A191 k m p c' q' st') st := by
  refine Eventually.bind (room hp hgo hpre p i c q pos st hA) fun st1 ⟨c', q', h1⟩ => ?_
  have hle : pos ≤ (ToBytes.dlI m p i).length := by
    rw [h1.ins]
    exact (List.takeWhile_sublist _).length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hroom := h1.room
    have hb := h1.dv.buf (by omega)
    exact placeM hp hmv hpre p i c' q' pos st1 h1 hlt (htop _ _ _ hb.lv (by omega))
  · exact placeS hp hpre p i c' q' pos st1 h1 heq

end

end

end X86.Pilot.ToBytes
