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
theorem leafHasherHash [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hash_d0f4fd82.offset) LeafHash.Pre LeafHash.Post :=
  LeafHash.spec (X86.Code.F.Hash_d0f4fd82.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_bcfacf79.placed h) X86.Code.F.Vec_from_elem_global_bcfacf79.entry_at
      (fromElemU8 h hlibc)) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.entry_at (hashMany h)) hlibc.free

/-- The `FnOnce` shim of `commit_words`' closure: `hash` over the closure's `self`, at its address in the program. -/
theorem commitWordsShim [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Call_once_shim_vtable_0_5b770d18.offset) LeafHashShim.Pre LeafHashShim.Post :=
  LeafHashShim.specShim (X86.Code.F.Call_once_shim_vtable_0_5b770d18.placed h)
    (Spec.at_entry (X86.Code.F.Hash_d0f4fd82.placed h) X86.Code.F.Hash_d0f4fd82.entry_at (leafHasherHash h hlibc))

/-- `commit_words`' closure: `hash` over the closure's `self`, at its address in the program. -/
theorem commitWordsClosure [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Commit_words_closure_0_6eccea46.offset) LeafHashShim.Pre LeafHashShim.Post :=
  LeafHashShim.specClosure (X86.Code.F.Commit_words_closure_0_6eccea46.placed h)
    (Spec.at_entry (X86.Code.F.Hash_d0f4fd82.placed h) X86.Code.F.Hash_d0f4fd82.entry_at (leafHasherHash h hlibc))

end

end X86.Pilot
