module

public import X86.Pilot.STHPost4

/-!
# `Hints::push` in `ADCallees.HPush`'s terms: the postcondition

`post_of`: `HPush.Pre K hs m` and `Hints::push`'s register-level postcondition with its frame (`STPush.PostF`) give
`HPush.Post K hs m m'`: the hints (`hitCase`, `missCase`), the frame from `STPush.PFr`, the saved registers.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

/-- `Hints::push`'s window lies in the caller's. -/
theorem winK2 {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m : MachineData} (h : HPush.Pre K hs m) {b : BitVec 64}
    (hb : InRange (STPush.W m) (stack + 328) b) : InRange (W K m) (stack + K) b := by
  have hs' := h.stk
  obtain ⟨hWK, -⟩ := hs'.nat
  have h0 := hs'.sp
  have w0 := hs'.wNw
  unfold NoWrap at w0
  have hW3 : (STPush.W m).toNat = (rspOf m).toNat - (stack + 328) := toNat_below (by omega)
  rw [inRange_iff (by omega_only [hW3, h0, w0, hWK, hK])] at hb
  rw [inRange_iff (by omega_only [w0])]
  omega_only [hb, hW3, hWK, h0, hK]

/-- **`HPush.Post` from `Hints::push`'s register-level postcondition.** -/
theorem post_of (hsz : 0 < size) {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m m' : MachineData}
    (h : HPush.Pre K hs m) (hp : STPush.PostF m m') : HPush.Post K hs m m' := by
  obtain ⟨⟨m1, mS, hA, ⟨hsv, hc⟩, hvp, hcs, hko, hdf⟩, hfr⟩ := hp
  have hPK : P3 hs m m' ∧ KO hs m m' := by
    rcases hidx : STStream.idxOf m1 with _ | i
    · rw [hidx] at hc
      exact missCase hsz hK h hA hsv hidx hc hvp hko
    · rw [hidx] at hc
      obtain ⟨hrax, hf, hk, hl⟩ := hc
      exact hitCase hsz hK h hA hidx hrax hf hk hl hvp hko
  obtain ⟨⟨p1, p2, p3⟩, ko⟩ := hPK
  refine ⟨p1, p2, p3, hfr.mono fun a ha => ?_, hcs, ko, hdf⟩
  unfold STPush.PFr at ha
  rcases ha with h1 | h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1
  · exact .inr (.inr (.inr (.inl (winK2 hK h h1))))
  · exact .inr (.inr (.inr (.inr h1)))
  · exact .inl h1
  · exact .inr (.inl ⟨blkR m.dmem (HPush.hOf m) 48, mem_blk0, h1⟩)
  · have hi' : i < hs.length := (hintsAt_iff.mp h.hints).2.1 ▸ hi
    have es : STPush.svA m.dmem (reg m .rdi) i = hEnt m.dmem (HPush.hOf m) i + BitVec.ofNat 64 24 := by
      unfold STPush.svA hEnt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [es] at h1
    exact .inr (.inl ⟨blkR m.dmem (hEnt m.dmem (HPush.hOf m) i + BitVec.ofNat 64 24) 24, mem_blkS hi', h1⟩)
  · exact .inr (.inr (.inl h1))

end

end X86.Pilot.STHPush
