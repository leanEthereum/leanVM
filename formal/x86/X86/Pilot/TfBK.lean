module

public import X86.Pilot.TfBKEntry
public import X86.Pilot.TfBKAlloc
public import X86.Pilot.TfBKSlice
public import X86.Pilot.TfBKFree
public import X86.Pilot.TfBKRec
public import X86.Pilot.TfB

/-!
# `transform_block` keeping the registry: the contract

`TfB.spec_of_steps` with `RegKept` carried from the allocation to the return: the recursion over `rOf` on `PostK`,
the slices' and the recursive calls' loops by `Sym.loop`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`transform_block`'s contract with `RegKept`.** -/
theorem specK {k : Nat} (hp : Placed code k) (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hly : Spec (Labels.label lyL) Lay.Pre LayPost) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre PostK := by
  refine Spec.rec_placed hp entry_at rOf fun n hself m ⟨hpre, hn⟩ => ?_
  suffices hr : Eventually (stepX) (RetK m) ⟨m, Host.addrOf k⟩ from
    hr.mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩
  refine Eventually.bind (entryK hp htic hdn hpre) fun st h => h.elim (fun r => .done _ r) fun h65 => ?_
  refine Eventually.bind (allocK hp hra hpre h65) fun st1 ⟨v, h89, rk⟩ => ?_
  have toRec : ∀ st, At135 k m 0 st → RegKept m st.data → Eventually (stepX) (RetK m) st := fun st h135 rk =>
    Sym.loop (Q := RetK m) (fun c st => ∃ j, c = cnt m - j ∧ At135 k m j st ∧ RegKept m st.data)
      (fun _ st ⟨j, hc, hA, rk⟩ => Eventually.mono (Eventually.bind (rec135K hp hself hpre hn hA rk)
        fun st' ⟨h', rk'⟩ => ret150K hp hpre h' rk') fun st' h' =>
        h'.elim (fun ⟨h', rk'⟩ => .inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h', rk'⟩) .inl)
      ⟨0, rfl, h135, rk⟩
  refine Sym.loop (Q := RetK m) (fun c st => ∃ j, c = cnt m - j ∧ At89 k m v j st ∧ RegKept m st.data)
    (fun _ st ⟨j, hc, hA, rk⟩ => ?_) ⟨0, rfl, h89, rk⟩
  refine Eventually.bind (sliceK hp hly hpre hA rk) fun st' h' => ?_
  rcases h' with ⟨h', rk'⟩ | ⟨h', rk'⟩
  · exact .done _ (.inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h', rk'⟩)
  · exact Eventually.mono (Eventually.bind (lyFreeK hp hfree hpre h' rk') fun st2 ⟨h2, rk2⟩ => toRec st2 h2 rk2)
      fun _ h => .inl h

end

end

end X86.Pilot.TfB
