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
theorem leafHasherHashRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Hash_d0f4fd82.offset) LeafHash.Pre LeafHash.PostRg :=
  LeafHash.specRg (X86.Code.F.Hash_d0f4fd82.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_bcfacf79.placed h) X86.Code.F.Vec_from_elem_global_bcfacf79.entry_at
      (fromElemU8 h hlibc)) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.entry_at (hashMany h)) hlibc.free

/-- `commit_words`' closure restoring the registry, at its address in the program. -/
theorem commitWordsClosureRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Commit_words_closure_0_6eccea46.offset) LeafHashShim.Pre TfB.LeafRg :=
  LeafHashShim.specClosureRg (X86.Code.F.Commit_words_closure_0_6eccea46.placed h)
    (Spec.at_entry (X86.Code.F.Hash_d0f4fd82.placed h) X86.Code.F.Hash_d0f4fd82.entry_at (leafHasherHashRg h hlibc))

/-- **`AdditiveNttF64::transform_block::<[u8; 32]>` restoring the registry**, at its address in the program, libc's
allocator succeeding. -/
theorem transformBlockRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transform_block_d4d1c2fa.offset) TfB.Pre NC27.TfBRg :=
  TfB.specRg (X86.Code.F.Transform_block_d4d1c2fa.placed h)
    (Spec.at_entry (X86.Code.F.Transform_in_cache_c61cfb78.placed h) X86.Code.F.Transform_in_cache_c61cfb78.entry_at
      (transformInCache h))
    (Spec.at_entry (X86.Code.F.Commit_words_closure_0_6eccea46.placed h) X86.Code.F.Commit_words_closure_0_6eccea46.entry_at
      (commitWordsClosureRg h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Layers_5895b2a7.placed h) X86.Code.F.Layers_5895b2a7.entry_at (layersRg h hlibc)) hlibc.free

/-- **`transform`'s pool task (`New_call_27`) keeping `RegInv`**, at its address in the program. -/
theorem newCall27KRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_5cc2dc65.offset) (NC27.Pre R) (NC27.PostKRg R) :=
  NC27.specKRg (X86.Code.F.New_call_5cc2dc65.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block_d4d1c2fa.placed h) X86.Code.F.Transform_block_d4d1c2fa.entry_at (transformBlockRg h hlibc))

end

end X86.Pilot
