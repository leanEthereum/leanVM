module

public import X86.Pilot.NC6TWPPre3

/-!
# `New_call_6` under `write_pairs`' dispatch: `TWP.TaskSpec` from `New_call_6`'s contract

`out_of`: `New_call_6`'s postcondition is the family's return (`fam X m q`); `taskSpec`: given `Adapt D X`,
`New_call_6`'s contract (for every pair semantics) is `write_pairs`' task contract `TWP.TaskSpec D X`.
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

theorem xs_eq : ∀ (n : Nat) (f : Nat → BitVec 64), NC6Model.xs n f = TWP.xsN n f
  | 0, _ => rfl
  | n + 1, f => by rw [NC6Model.xs, TWP.xsN, xs_eq n f]

variable [AllocModel] [XHostV] {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat}

/-- **`New_call_6`'s return is the family's.** -/
theorem out_of (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) {m1' : MachineData} (hq : NC6Model.Post (pvOf X m) m1 m1') :
    TaskOut (fam X m q) md s e m1 m1' := by
  have hv := view h hD hi hs he
  obtain ⟨hsl, hrw, hfr, hsv⟩ := hq
  refine ⟨⟨fun b h1 h2 w hw => ?_, fun i h1 h2 => ?_⟩, hfr.mono fun p hx => ?_, hsv⟩
  · have h' := hsl b (by rw [hv.s]; exact h1) (by rw [hv.e]; exact h2) w hw
    rw [hv.slotA, ← add_ofNat_add] at h'
    rw [h']
    unfold NC6Model.slotV NC6Model.accV TWP.slotV TWP.xsR
    simp only [hv.lo, xs_eq]
    rfl
  · exact hrw i (by rw [hv.s, hv.lo]; exact h1) (by rw [hv.e, hv.lo]; exact h2)
  · unfold NC6Model.XT at hx
    rw [hv.s, hv.e, hv.slotA, hv.lo, hv.lo] at hx
    rcases hx with hk | hsl' | ⟨i, i1, i2, hc⟩
    · right
      show InRange (stackWin X.S m1) X.S p
      rw [hA.S]
      exact hk
    · exact .inl (.inl hsl')
    · rw [hv.rowsA, hv.rowsL] at hc
      exact .inl (.inr (chunk_in h i1 i2 hc))

/-- **`write_pairs`' task contract** from `New_call_6`'s, given `Adapt D X`. -/
theorem taskSpec (hA : Adapt D X)
    (h6 : ∀ P, Spec (Labels.label X86.Code.F.New_call_2f8a699f.sym) (NC6Model.Pre P) (NC6Model.Post P)) :
    TWP.TaskSpec D X := by
  intro m q md h hD s e hs he m1 hm1
  rw [show callOf md = _ from hD.call]
  exact Eventually.mono (h6 (pvOf X m) m1 (pre_of hA h hD hm1 hs he)) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, out_of hA h hD hm1 hs he h3⟩

end

end X86.Pilot.NC6TWP
