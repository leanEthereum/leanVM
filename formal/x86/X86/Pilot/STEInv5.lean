module

public import X86.Pilot.STEInv4

/-!
# `Hints::extend`: the hints after a turn's append

`hsx_app`: from `HSx H O d` and the append of `other`'s stream `t` onto `self`'s stream `i` (`VApp`, writes elsewhere
in the window), `HSx (appI H i O[t].2) (emp O t)`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

/-- **After the append.** -/
theorem hsx_app (hsz : 0 < size) {m : MachineData} {H O : List Strm} {d d2 : DataMem} {i t : Nat}
    (hp : Pre K o hs os m) (hx : HSx K o hs os m H O d) (hi : i < H.length) (ht : t < O.length)
    (va : VApp (sA d (selfOf m) i) (sA d o t) (O[t]'ht).2.length d d2 (InRange (W K m) (stack + K))) :
    HSx K o hs os m (appI H i (O[t]'ht).2) (emp O t) d2 := by
  have F := hp.far hsz
  obtain ⟨sM, oM⟩ := hdrM hp hx
  have wN' : NoWrap (W K m) (stack + K) := hp.stk.wNw.mono (by omega)
  have c : ACtx d d2 (selfOf m) o H O i t [(W K m, stack + K + 8)] (InRange (W K m) (stack + K)) := by
    refine ⟨hx.self, hx.oth, hi, ht, hx.sep, sM, hp.hMap.2, F.sG, oM, hp.oMap.2, F.oG, fun r hr _ => ?_, va,
      fun r hr u hu => ?_⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨winM hp hx, hp.stk.wNw⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact not_inRange_of_apart (F.sW.mono (Nat.le_refl _) (by omega)) hp.hMap.2 wN' hu
      rcases List.mem_cons.mp hr with rfl | hr
      · exact not_inRange_of_apart (F.oW.mono (Nat.le_refl _) (by omega)) hp.oMap.2 wN' hu
      · obtain ⟨b1, b2, -, -⟩ := hsx_bk hx hr
        have h0 : r.2 ≠ 0 := by omega
        exact not_inRange_of_apart ((b2 h0 (by omega)).mono (Nat.le_refl _) (by omega)) (b1 h0).2.1 wN' hu
  obtain ⟨p1, p2, p3, p4⟩ := c.post
  obtain ⟨n2, s2, k2⟩ := frm_trans hx.new hx.so hx.ko p2 p3 (fun q hq => by
    rcases hq with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr h)) p4
  exact ⟨c.hintsV, c.hintsO, fun u hu => (c.hdrO u hu).trans (hx.oh u hu), p1, n2, s2, k2⟩

end

end X86.Pilot.STE
