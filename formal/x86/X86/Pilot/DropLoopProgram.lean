module

public import X86.Pilot.DropLoopCopies
public import X86.Code.Placed

/-!
# The drop glues of vectors of structs in the program

`DropLoop`'s contracts at their functions' addresses in the program, libc's `free` assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<MerklePath> as Drop>::drop`, each path's two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropLoop_merkle [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_a05cf5a5.offset) (DropLoop.Pre DropLoop.merkle) (DropLoop.Post DropLoop.merkle) :=
  DropLoop.spec (X86.Code.F.Drop_a05cf5a5.placed h) DropLoop.merkle_ok hlibc.free

/-- `<Vec<[Vec<[[u8; 32]; 2]>; 2]> as Drop>::drop`, each element's two vectors freed: its contract at its address in
the program, libc's `free` assumed. -/
theorem dropLoop_pairs [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_10d7844f.offset) (DropLoop.Pre DropLoop.pairs) (DropLoop.Post DropLoop.pairs) :=
  DropLoop.spec (X86.Code.F.Drop_10d7844f.placed h) DropLoop.pairs_ok hlibc.free

/-- The drop glue of `Vec<DeferredBytecodeClaim>`, each claim's vector then the outer buffer freed: its contract at its
address in the program, libc's `free` assumed. -/
theorem dropLoop_claims [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_62066940.offset) (DropLoop.Pre DropLoop.claims)
      (DropLoop.Post DropLoop.claims) :=
  DropLoop.spec (X86.Code.F.Ptr_drop_glue_62066940.placed h) DropLoop.claims_ok hlibc.free

/-- The drop glue of `whir::ProverData`, a vector, then a `Vec<Vec<_>>`'s vectors and buffer freed: its contract at its
address in the program, libc's `free` assumed. -/
theorem dropLoop_proverData [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_97d6080b.offset) (DropLoop.Pre DropLoop.proverData)
      (DropLoop.Post DropLoop.proverData) :=
  DropLoop.spec (X86.Code.F.Ptr_drop_glue_97d6080b.placed h) DropLoop.proverData_ok hlibc.free

end

end X86.Pilot
