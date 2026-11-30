module

public import X86.Pilot.SweepNC26Program
public import X86.Pilot.NC27Rg
public import X86.Pilot.TfBRg
public import X86.Pilot.NC26RgProgram
public import X86.Pilot.LeafHashProgram
public import X86.Pilot.LeafHashRg

/-!
# `transform`'s pool task keeping the registry's invariant, in the program

`leafHasherHashRg`, `commitWordsClosureRg`: `LeafHasher::hash` and `commit_words`' closure restoring the registry under
`Alloc.RegInv` (`LeafHash.specRg`, `LeafHashShim.specClosureRg`). `transformBlockRg`: `transform_block` restoring it
(`TfB.specRg`, `NC27.TfBRg`). `newCall27KRg`: `New_call_27` with `NC27.PostKRg` (`NC27.specKRg`).
-/

namespace X86.Pilot

@[expose] public section

/-- `<stable_pcs::merkle::LeafHasher>::hash` restoring the registry, at its address in the program. -/
theorem leafHasherHashRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hash.offset) LeafHash.Pre LeafHash.PostRg :=
  LeafHash.specRg (X86.Code.F.Hash.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_2.placed h) X86.Code.F.Vec_from_elem_global_2.entry_at
      (fromElemU8 h hlibc)) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit.entry_at (hashMany h)) hlibc.free

/-- `commit_words`' closure restoring the registry, at its address in the program. -/
theorem commitWordsClosureRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Commit_words_closure_0.offset) LeafHashShim.Pre TfB.LeafRg :=
  LeafHashShim.specClosureRg (X86.Code.F.Commit_words_closure_0.placed h)
    (Spec.at_entry (X86.Code.F.Hash.placed h) X86.Code.F.Hash.entry_at (leafHasherHashRg h hlibc))

/-- **`AdditiveNttF64::transform_block::<[u8; 32]>` restoring the registry**, at its address in the program, libc's
allocator succeeding. -/
theorem transformBlockRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transform_block.offset) TfB.Pre NC27.TfBRg :=
  TfB.specRg (X86.Code.F.Transform_block.placed h)
    (Spec.at_entry (X86.Code.F.Transform_in_cache.placed h) X86.Code.F.Transform_in_cache.entry_at
      (transformInCache h))
    (Spec.at_entry (X86.Code.F.Commit_words_closure_0.placed h) X86.Code.F.Commit_words_closure_0.entry_at
      (commitWordsClosureRg h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Layers.placed h) X86.Code.F.Layers.entry_at (layersRg h hlibc)) hlibc.free

/-- **`transform`'s pool task (`New_call_27`) keeping `RegInv`**, at its address in the program. -/
theorem newCall27KRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_27.offset) (NC27.Pre R) (NC27.PostKRg R) :=
  NC27.specKRg (X86.Code.F.New_call_27.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block.placed h) X86.Code.F.Transform_block.entry_at (transformBlockRg h hlibc))

end

end X86.Pilot
