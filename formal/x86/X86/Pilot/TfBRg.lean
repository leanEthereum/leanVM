module

public import X86.Pilot.TfBRgS
public import X86.Pilot.TfBRgF
public import X86.Pilot.TfBRgR
public import X86.Pilot.TfBRgT
public import X86.Pilot.TfBK

/-!
# `transform_block` keeping the registry's invariant: the contract

`TfB.specK` with `RS` (`RV` while the slices' `Vec` is live) carried from the entry to the return: the registry restored
when the entry has `Alloc.RegInv` (`PostRg`, which is `NC27.TfBRg`), given the leaf hashes' closure's and `layers`'
contracts restoring it.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`transform_block`'s contract restoring the registry.** -/
theorem specRg {k : Nat} (hp : Placed code k) (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafRg)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hly : Spec (Labels.label lyL) Lay.Pre NC26.LayPostRg) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre PostRg := by
  refine Spec.rec_placed hp entry_at rOf fun n hself m ⟨hpre, hn⟩ => ?_
  suffices hr : Eventually (stepX) (RetRg m) ⟨m, Host.addrOf k⟩ from
    hr.mono fun _ ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, ⟨h3, h4⟩, h5⟩
  refine Eventually.bind (entryRg hp htic hdn hpre) fun st h => h.elim (fun r => .done _ r) fun h65 => ?_
  refine Eventually.bind (allocRg hp hra hpre h65) fun st1 ⟨v, h89, rk, rv⟩ => ?_
  have toRec : ∀ st, At135 k m 0 st → RegKept m st.data → RS m st.data → Eventually (stepX) (RetRg m) st :=
    fun st h135 rk rs => Sym.loop (Q := RetRg m)
      (fun c st => ∃ j, c = cnt m - j ∧ At135 k m j st ∧ RegKept m st.data ∧ RS m st.data)
      (fun _ st ⟨j, hc, hA, rk, rs⟩ => Eventually.mono (Eventually.bind (rec135Rg hp hself hpre hn hA rk rs)
        fun st' ⟨h', rk', rs'⟩ => ret150Rg hp hpre h' rk' rs') fun st' h' =>
        h'.elim (fun ⟨h', rk', rs'⟩ => .inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h', rk', rs'⟩)
          .inl)
      ⟨0, rfl, h135, rk, rs⟩
  refine Sym.loop (Q := RetRg m)
    (fun c st => ∃ j, c = cnt m - j ∧ At89 k m v j st ∧ RegKept m st.data ∧ RV m v st.data)
    (fun _ st ⟨j, hc, hA, rk, rv⟩ => ?_) ⟨0, rfl, h89, rk, rv⟩
  refine Eventually.bind (sliceRg hp hly hpre hA rk rv) fun st' h' => ?_
  rcases h' with ⟨h', rk', rv'⟩ | ⟨h', rk', rv'⟩
  · exact .done _ (.inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h', rk', rv'⟩)
  · exact Eventually.mono (Eventually.bind (lyFreeRg hp hfree hpre h' rk' rv') fun st2 ⟨h2, rk2, rs2⟩ =>
      toRec st2 h2 rk2 rs2) fun _ h => .inl h

end

end

end X86.Pilot.TfB
