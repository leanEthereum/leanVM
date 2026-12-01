module

public import X86.Pilot.RegVCoordE
public import X86.Pilot.RegVCoordL

/-!
# `tables::C::coord` with the registry kept: the contract

`specV`: `spec` with `PostV`, every registry entry at a data byte kept (the new `Sum` buffers are fresh).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The contract with the registry kept** (`spec` with `PostV`). -/
theorem specV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) Pre PostV := by
  refine Spec.rec_placed hp entry_at dOf fun n hself m ⟨hpre, hn⟩ => ?_
  subst hn
  have key : ∀ c, cOf m = c → CAt m.dmem (Zm m) (pOf m) c →
      Eventually (stepX) (RetCV m (c.coord (baseOf m))) ⟨m, Host.addrOf k⟩ := by
    intro c hc hd
    cases hd with
    | K ht _ _ hv =>
      simp only [C.coord]
      exact entryKV hp hpre ht hv
    | Col ht _ _ hv =>
      simp only [C.coord]
      exact entryColV hp hpre ht hv
    | G ht _ _ hv he =>
      simp only [C.coord]
      exact entryGV hp hpre ht hv he
    | P ht _ _ hv hj he =>
      simp only [C.coord]
      exact entryPV hp hpre ht hv hj he
    | @S _ q cs ht _ _ hq hl hlt hnw hch =>
      have hs : SOk m q cs := ⟨hc, hlt, hnw, hch⟩
      rw [show (C.S cs).coord (baseOf m) = .sum (C.coordL (baseOf m) cs) by simp only [C.coord]]
      refine Eventually.bind (entrySV hp hra hpre hs ht hq hl) fun st h => ?_
      rcases h with ⟨rfl, hr⟩ | ⟨pb, hH⟩
      · rw [show C.coordL (baseOf m) [] = [] by simp only [C.coordL]]
        exact .done _ hr
      · exact Sym.loop (Q := RetCV m (.sum (C.coordL (baseOf m) cs)))
          (fun n st => ∃ j, n = cs.length - j ∧ HeadV k m q cs pb j st)
          (fun _ st ⟨j, hn, hH⟩ => Eventually.bind (callStepV hp hpre hself hs hH) fun _ hA =>
            Eventually.mono (copyStepV hp hpre hs hA) fun _ h => h.elim
              (fun hH' => .inr ⟨cs.length - (j + 1), by have := hH.1.lt; omega, j + 1, rfl, hH'⟩) .inl)
          ⟨0, rfl, hH⟩
  exact key _ rfl hpre.dec

end

end X86.Pilot.Coord
