module

public import X86.Pilot.CoordCopy
public import X86.Cfg.Rec

/-!
# Pilot: `tables::C::coord`, a recursive function that allocates

`c.coord(base)` (`crates/stable_prover/lean_vm_core/src/tables.rs`) dispatches on the `C`'s tag through
`.LJTI161_0`: `K`, `Col`, `G` and `P` write their `Coord` at once; `S(cs)` allocates `32 n` bytes by `__rust_alloc`
(nonnull, `MallocKit.NonNull`) and fills them with its elements' `Coord`s, each by a recursive call into this frame
and a copy. The contract (`spec`) follows by `Spec.rec_placed` on the decoded tree's depth `dOf`: the recursive call's
contract is the one being proved, at a smaller depth (`callStep`). The model is `C.coord` on the tree `CAt` decodes.
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The contract**: placed anywhere, given `__rust_alloc`'s with a nonnull result, `coord` writes the model's
`Coord` of the decoded `C` at the output. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) Pre Post := by
  refine Spec.rec_placed hp entry_at dOf fun n hself m ⟨hpre, hn⟩ => ?_
  subst hn
  have key : ∀ c, cOf m = c → CAt m.dmem (Zm m) (pOf m) c →
      Eventually (stepX) (RetC m (c.coord (baseOf m))) ⟨m, Host.addrOf k⟩ := by
    intro c hc hd
    cases hd with
    | K ht _ _ hv =>
      simp only [C.coord]
      exact entryK hp hpre ht hv
    | Col ht _ _ hv =>
      simp only [C.coord]
      exact entryCol hp hpre ht hv
    | G ht _ _ hv he =>
      simp only [C.coord]
      exact entryG hp hpre ht hv he
    | P ht _ _ hv hj he =>
      simp only [C.coord]
      exact entryP hp hpre ht hv hj he
    | @S _ q cs ht _ _ hq hl hlt hnw hch =>
      have hs : SOk m q cs := ⟨hc, hlt, hnw, hch⟩
      rw [show (C.S cs).coord (baseOf m) = .sum (C.coordL (baseOf m) cs) by simp only [C.coord]]
      refine Eventually.bind (entryS hp hra hpre hs ht hq hl) fun st h => ?_
      rcases h with ⟨rfl, hr⟩ | ⟨pb, hH⟩
      · rw [show C.coordL (baseOf m) [] = [] by simp only [C.coordL]]
        exact .done _ hr
      · exact Sym.loop (Q := RetC m (.sum (C.coordL (baseOf m) cs)))
          (fun n st => ∃ j, n = cs.length - j ∧ Head k m q cs pb j st)
          (fun _ st ⟨j, hn, hH⟩ => Eventually.bind (callStep hp hpre hself hs hH) fun _ hA =>
            Eventually.mono (copyStep hp hpre hs hA) fun _ h => h.elim
              (fun hH' => .inr ⟨cs.length - (j + 1), by have := hH.lt; omega, j + 1, rfl, hH'⟩) .inl)
          ⟨0, rfl, hH⟩
  exact key _ rfl hpre.dec

end

end X86.Pilot.Coord
