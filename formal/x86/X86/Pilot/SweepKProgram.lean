module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.FromIter4
public import X86.Pilot.FromIterGp
public import X86.Code.F.From_iter_d085f9ef
public import X86.Code.F.From_iter_8f0289cc

/-!
# Sweep K in the program

`Vec<E>::from_iter` over a slice of `F128` (`From_iter_4`) by `FromIter4.spec`: `__rust_alloc` and `Vec<E>::reserve`
(`Reserve_3`) discharged, libc's allocator succeeding. `Vec<F128>::from_iter` over bytes by `g_pow` (`From_iter`) by
`FromIterGp.spec`: `__rust_alloc`, `Vec<F128>::reserve` (`Reserve_2`) and `g_pow` (`Field_g_pow`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `Vec<E>::from_iter(slice.iter().map(to_scalar))` (`stable_lean_vm_core::cpu`): its contract at its address in the
program, libc's allocator succeeding. -/
theorem fromIter4 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_d085f9ef.offset) FromIter4.Pre FromIter4.Post :=
  FromIter4.spec (X86.Code.F.From_iter_d085f9ef.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Reserve_b721962b.placed h) X86.Code.F.Reserve_b721962b.entry_at
      (GrowNN.reserve_3 h hlibc))

/-- `Vec<F128>::from_iter(bytes.iter().map(|&b| g_pow(b as u32).into()))` (`stable_primitives::field`): its contract at
its address in the program, libc's allocator succeeding. -/
theorem fromIterGp [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_8f0289cc.offset) FromIterGp.Pre FromIterGp.Post :=
  FromIterGp.spec (X86.Code.F.From_iter_8f0289cc.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Reserve_7affa5a9.placed h) X86.Code.F.Reserve_7affa5a9.entry_at
      (GrowNN.reserve_2 h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))

end

end X86.Pilot
