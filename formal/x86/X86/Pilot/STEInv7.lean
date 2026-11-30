module

public import X86.Pilot.STEInv6

/-!
# `Hints::extend`: a turn's `Hints::stream` to `AH`

`ah_of`: at turn `t`'s call of `Hints::stream` (`AtS` with the hints after `t` turns), its postcondition gives `AH`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

omit [AllocModel] in
theorem oAt_names {t : Nat} (h : ∀ s ∈ os, s.1.length < 2 ^ 32) : ∀ s ∈ oAt os t, s.1.length < 2 ^ 32 := by
  intro s hs'
  unfold oAt hEmpty at hs'
  rcases List.mem_append.mp hs' with h1 | h1
  · obtain ⟨s', hs1, rfl⟩ := List.mem_map.mp h1
    exact h s' (List.mem_of_mem_take hs1)
  · exact h s (List.mem_of_mem_drop h1)

/-- **`AH` after turn `t`'s `Hints::stream`.** -/
theorem ah_of (hsz : 0 < size) (hK : 344 ≤ K) {m m1 mS : MachineData} {t : Nat} (hp : Pre K o hs os m)
    (ha : AtS K o hs os m (hExt hs (os.take t)) (oAt os t) t m1) (hq : STStream.Post m1 mS) :
    ∃ i, reg mS .rax = sA mS.dmem (selfOf m) i ∧ AH K o hs os m t i mS.dmem ∧
      SameOutside m1.dmem mS.dmem (fun q => InRange (selfOf m) 24 q ∨
        InAny (hBlksOf m1.dmem (selfOf m) (hExt hs (os.take t))) q ∨ InRange base size q ∨
        InRange (STStream.W m1) (stack + 280) q ∨ m1.dmem.get? q = none) := by
  have ht : t < os.length := by have := ha.ht; rwa [oAt_length] at this
  have hl : (hExt hs (os.take t)).length < 2 ^ 32 := by
    have := hExt_len hs (os.take t)
    have := hp.fit.1
    simp only [List.length_take] at *
    omega
  have hn := oAt_names (t := t) fun s hs' => hp.fit.2.1 s (List.mem_append_right _ hs')
  obtain ⟨i, happ, hi, hrax, hx, hso⟩ := hsx_stream hsz hK hp ha hl hn hq
  rw [oAt_getD ht] at happ hi hx
  exact ⟨i, hrax, ⟨ht, hx, hi, happ⟩, hso⟩

end

end X86.Pilot.STE
