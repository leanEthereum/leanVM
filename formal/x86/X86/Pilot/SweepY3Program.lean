module

public import X86.Pilot.Program
public import X86.Pilot.NC24
public import X86.Code.F.New_call_de135192
public import X86.Pilot.FI3
public import X86.Code.F.From_iter_1798d114
public import X86.Code.F.Coord_83ad8409
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Sweep Y3 in the program

`Vec<Coord>::from_iter` over `&[C]` (`From_iter_3`, `Table::flushes`) by `FI3.spec`: `__rust_alloc` and
`tables::C::coord` (`Coord`) discharged, libc's allocator succeeding; the pool task of `MerkleTree::from_leaves`
(`New_call_24`) by `NC24.spec`, `hash_many`'s contract discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `Vec<leaf::Coord>::from_iter` over `cs.iter().map(|c| c.coord(*base))` (`stable_lean_vm_core`): its contract at its
address in the program, `__rust_alloc`'s and `coord`'s discharged, libc's allocator succeeding. -/
theorem fromIterCoord [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_iter_1798d114.offset) FI3.Pre FI3.Post :=
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)
  FI3.spec (X86.Code.F.From_iter_1798d114.placed h) hra
    (Spec.at_entry (X86.Code.F.Coord_83ad8409.placed h) X86.Code.F.Coord_83ad8409.entry_at (Coord.spec (X86.Code.F.Coord_83ad8409.placed h) hra))

/-- The pool task of `stable_pcs::merkle::MerkleTree::from_leaves` (`for_each` over `chunks_mut`): its contract at its
address in the program, `hash_many`'s discharged. -/
theorem merkleLeavesTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_de135192.offset) NC24.Pre NC24.Post :=
  NC24.spec (X86.Code.F.New_call_de135192.placed h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.entry_at (hashMany h))

end

end X86.Pilot
