module

public import X86.Pilot.TfB
public import X86.Pilot.TfBAlloc
public import X86.Pilot.TfBLayCall
public import X86.Pilot.TfBFreeStep
public import X86.Pilot.TfBRet

/-!
# `transform_block`: the contract

The steps (`steps`: the `Vec`'s allocation, a slice, `layers` then `free`, a recursive call and the next turn or the
return) and the contract (`spec`), given `transform_in_cache`'s, `done`'s, `__rust_alloc`'s, `layers`' (with its
registry fact, `LayPost`) and `free`'s.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The steps** at every depth. -/
theorem steps {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hly : Spec (Labels.label lyL) Lay.Pre LayPost) (hfree : Spec (Labels.label "free") FreePre FreePost) (n : Nat)
    (hself : Spec (Labels.label selfL) (fun m => Pre m ∧ rOf m < n) Post) : Steps k n where
  alloc _ _ hpre h := alloc hp hra hpre h
  slice _ _ _ _ hpre h := slice hp hly hpre h
  lyFree _ _ _ hpre h := lyFree hp hfree hpre h
  recur _ _ _ hpre hn h := Eventually.bind (rec135 hp hself hpre hn h) fun _ h' => ret150 hp hpre h'

/-- **`transform_block`'s contract.** -/
theorem spec {k : Nat} (hp : Placed code k) (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hly : Spec (Labels.label lyL) Lay.Pre LayPost) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post :=
  spec_of_steps hp htic hdn fun n hself => steps hp hra hly hfree n hself

end

end

end X86.Pilot.TfB
