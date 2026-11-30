module

public import X86.Pilot.Program
public import X86.Pilot.LeafHash
public import X86.Pilot.LeafHashShim

/-!
# `LeafHasher::hash` and its closures in the program

`LeafHasher::hash` by `LeafHash.spec`, `from_elem_global`'s, `memcpy`'s and `hash_many`'s contracts discharged; the
closure of `whir::commit_words` and its `FnOnce` shim by `LeafHashShim`.
-/

namespace X86.Pilot

@[expose] public section

/-- `<stable_pcs::merkle::LeafHasher>::hash`: its contract at its address in the program, given libc. -/
theorem leafHasherHash [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hash.offset) LeafHash.Pre LeafHash.Post :=
  LeafHash.spec (X86.Code.F.Hash.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_2.placed h) X86.Code.F.Vec_from_elem_global_2.entry_at
      (fromElemU8 h hlibc)) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit.entry_at (hashMany h)) hlibc.free

/-- The `FnOnce` shim of `commit_words`' closure: `hash` over the closure's `self`, at its address in the program. -/
theorem commitWordsShim [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Call_once_shim_vtable_0.offset) LeafHashShim.Pre LeafHashShim.Post :=
  LeafHashShim.specShim (X86.Code.F.Call_once_shim_vtable_0.placed h)
    (Spec.at_entry (X86.Code.F.Hash.placed h) X86.Code.F.Hash.entry_at (leafHasherHash h hlibc))

/-- `commit_words`' closure: `hash` over the closure's `self`, at its address in the program. -/
theorem commitWordsClosure [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Commit_words_closure_0.offset) LeafHashShim.Pre LeafHashShim.Post :=
  LeafHashShim.specClosure (X86.Code.F.Commit_words_closure_0.placed h)
    (Spec.at_entry (X86.Code.F.Hash.placed h) X86.Code.F.Hash.entry_at (leafHasherHash h hlibc))

end

end X86.Pilot
