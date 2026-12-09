/-
  LeanVM.Guest.B1.Common.MonoP

  A completeness's tree predicate strengthened from its trees' placement: valid, `HeapBuf`s sized, placed at its
  frame pointer, of its words, loading from its region.
-/

module

public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.KeccakGkr.FlatGB

/-!
# Tree predicates from placement

`CompleteAtDTBR.monoP` and `CompleteAtFBT.monoP`: a predicate `T'` that follows from `T` on every tree the
completeness gives, with that tree's facts: valid on the call's words, its `HeapBuf`s sized (`BufsOk`), placed at
the frame pointer, of at most `B` words, its loads in its region and its data (`LoadsIn`), on a memory of `LowDef`.
`CompleteAtDTBR.andM`: a predicate kept beside `T` from the tree's validity on a memory holding its region.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A tree predicate from the tree's placement**, its words within the bound. -/
theorem CompleteAtDTBR.monoP {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hT : ∀ rd fp t rets, LowDef k rd → t.name = f → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      t.Placed coreProgram fs cert (fp, fp + t.block fs coreProgram.loop) → t.total fs ≤ B →
      t.LoadsIn coreProgram fs cert (RegionL Lin) (fp, fp + t.block fs coreProgram.loop) → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hTt⟩ := hr rd hl hm
    ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hT rd fp t rets hl hnm hv hb hp (htot ▸ hn) hli hTt⟩⟩

/-- **`CompleteAtDTBR.monoP` for a region depending on the frame pointer.** -/
theorem CompleteAtFBT.monoP {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B)
    (hT : ∀ rd fp t rets, LowDef k rd → t.name = f → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      t.Placed coreProgram fs cert (fp, fp + t.block fs coreProgram.loop) → t.total fs ≤ B →
      t.LoadsIn coreProgram fs cert (RegionL (Lin fp)) (fp, fp + t.block fs coreProgram.loop) → T rd t →
      T' rd t) :
    CompleteAtFBT fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hTt⟩ := hr rd hl hm
    ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hT rd fp t rets hl hnm hv hb hp (htot ▸ hn) hli hTt⟩⟩

/-- **A further tree predicate from the tree's validity and the memory holding its region**, kept beside `T`. -/
theorem CompleteAtDTBR.andM {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hT : ∀ rd t rets, LowDef k rd → MemL rd Lin → t.name = f → t.Valid coreProgram rd args rets → T rd t →
      T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ T' rd t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hTt⟩ := hr rd hl hm
    ⟨t, ⟨hnm, hv, hb, hp, htot, hli, hD⟩, hTt, hT rd t rets hl (Main.memL_append.mp hm).2 hnm hv hTt⟩⟩

end

end LeanVM.Guest.B1
