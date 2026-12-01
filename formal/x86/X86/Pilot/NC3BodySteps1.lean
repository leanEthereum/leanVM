module

public import X86.Pilot.NC3BodyIface
public import X86.Pilot.NC3BodyKit
public import X86.Pilot.NC3BodyWalks1
public import X86.Pilot.NC3Zero

/-!
# `product::polynomial`'s pool task (`New_call_3`): the body's `memset`s into the frame

`memset` of `block` (frame 10984, 24576 bytes) from 87 (`s87`). `mset`: what a `memset` of frame bytes from offset
`o ≥ 480` keeps, given the walk to it wrote below 32 only.
-/

namespace X86.Pilot.NC3BodySteps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyCuts
open X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface

@[expose] public section

variable [AllocModel] [XHostV]

/-- The frame bytes a `memset` of `n` bytes from frame offset `o` writes (with its red zone): in `Z`, missing the
item's index, `Bk`'s words and the sums. -/
theorem msetX {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {st : MachineState} (hB : Bk c m i j d0 sp bp st) {o n : Nat} (ho : 480 ≤ o) (hn : o + n ≤ 35584) {p : BitVec 64}
    (h : InRange (F m + BitVec.ofNat 64 o) n p ∨ InRange (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 40 p) :
    Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) ∧ (Lo m p → Av m p) ∧
      ¬InRange sp 49152 p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hz := zoneP hpre
  have hfo := f_add hpre (o := o) (by omega)
  have hr : (F m).toNat + o ≤ p.toNat ∧ p.toNat < (F m).toNat + o + n ∨
      (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := by
    rcases h with h | h
    · rw [inRange_iff (by rw [hfo]; omega_only [hn, g2, g3, g5]), hfo] at h
      exact .inl h
    · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
      exact .inr ⟨by omega_only [h], by omega_only [h, g1]⟩
  have hlo : Lo m p := by unfold Lo; omega_only [hr, hn, g1]
  refine ⟨.inl ⟨hlo, by unfold Cs; omega_only [hr, ho]⟩, fun _ => by omega_only [hr, ho],
    fun _ => by unfold Av; omega_only [hr, ho], fun hs => ?_⟩
  obtain ⟨b, hb, rfl⟩ := in_off hs
  exact stk_some hpre hB.it.k0 hlo (hB.snb.fresh b hb)

end

end X86.Pilot.NC3BodySteps1
