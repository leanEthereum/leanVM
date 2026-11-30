module

public import X86.Pilot.STHPost

/-!
# `Hints::push`'s postcondition: from the entry to `Hints::stream`'s call

`HPush.Pre`'s separation peeled (`Pre.sepE`, `Pre.sepB`); `kb1`, `bk1`: what lies apart from the caller's window is
kept at a machine `AtCall`; `hints1'`: the hints there.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

section
variable {K : Nat} {hs : List Strm} {m m1 : MachineData}

/-- The separation without the entry's header, the name, the window and the registry. -/
theorem sepE (h : HPush.Pre K hs m) :
    Sep ((HPush.hOf m, 24) :: blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs) :=
  sep_sub ((((List.sublist_append_left _ _).cons_cons _).cons _).cons _ |>.cons_cons _) h.sep

/-- The separation with the entry's header, without the name, the window and the registry. -/
theorem sepB (h : HPush.Pre K hs m) : Sep ((HPush.hOf m, 24) :: (HPush.eOf m, 24) ::
    blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs) :=
  sep_sub (((((List.sublist_append_left _ _).cons_cons _).cons _).cons_cons _).cons_cons _) h.sep

/-- The entry's block and header: apart from the window, the header from the registry. -/
theorem eFar (hsz : 0 < size) (h : HPush.Pre K hs m) :
    SR (blkR m.dmem (HPush.eOf m) 16) (W K m, stack + K + 8) ∧ Apart (HPush.eOf m) 24 base size := by
  obtain ⟨-, h2⟩ := sep_cons.mp h.sep
  obtain ⟨he, h3⟩ := sep_cons.mp h2
  obtain ⟨-, h4⟩ := sep_cons.mp h3
  obtain ⟨hE, -⟩ := sep_cons.mp h4
  exact ⟨hE _ (List.mem_append_right _ List.mem_cons_self),
    he _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self)))) (by dsimp only; omega) (by dsimp only; omega)⟩

/-- Kept at a machine `AtCall`: a range apart from the window. -/
theorem kb1 (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {a : BitVec 64} {n : Nat}
    (hN : NoWrap a n) (hW : Apart a n (W K m) (stack + K + 8)) : KB m.dmem m1.dmem a n :=
  fun _ hi => STHPush.at_get hK h.stk hA hN hW hi

theorem bk1 (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {r : BitVec 64 × Nat}
    (hr : r.2 ≠ 0 → NoWrap r.1 r.2 ∧ Apart r.1 r.2 (W K m) (stack + K + 8)) : BK m.dmem m1.dmem r := fun h0 =>
  ⟨kb1 hK h hA (hr h0).1 (hr h0).2, STHPush.at_live hK h.stk hA r.1⟩

/-- A block of the hints or the entry's: not wrapping, apart from the window. -/
theorem blkFar (hsz : 0 < size) (h : HPush.Pre K hs m) {r : BitVec 64 × Nat}
    (hr : r ∈ blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs) :
    r.2 ≠ 0 → NoWrap r.1 r.2 ∧ Apart r.1 r.2 (W K m) (stack + K + 8) := fun h0 => by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨(own_of h.evec h0).2.1, (eFar hsz h).1 h0 (by omega)⟩
  · exact ⟨(blks_own h.hints r hr h0).2.1, (far_of hsz h).bW r hr h0⟩

/-- **The hints and the entry at a machine `AtCall`.** -/
theorem hints1' (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) :
    HintsAt m1.dmem (HPush.hOf m) hs ∧ hBlksOf m1.dmem (HPush.hOf m) hs = hBlksOf m.dmem (HPush.hOf m) hs ∧
      KB m.dmem m1.dmem (HPush.eOf m) 24 ∧ BK m.dmem m1.dmem (blkR m.dmem (HPush.eOf m) 16) := by
  have F := far_of hsz h
  obtain ⟨-, hS⟩ := sep_cons.mp (sepE h)
  obtain ⟨-, hS⟩ := sep_cons.mp hS
  obtain ⟨a, b⟩ := hints_keep h.hints hS (kb1 hK h hA h.hMap.2 F.hW)
    fun r hr => bk1 hK h hA (blkFar hsz h (List.mem_cons_of_mem _ hr))
  exact ⟨a, b, kb1 hK h hA h.eMap.2 F.eW, bk1 hK h hA (blkFar hsz h List.mem_cons_self)⟩

end

end

end X86.Pilot.STHPush
