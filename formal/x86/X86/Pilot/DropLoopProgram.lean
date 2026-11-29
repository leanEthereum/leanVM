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
theorem dropLoop_merkle [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Drop_7.offset) (DropLoop.Pre DropLoop.merkle) (DropLoop.Post DropLoop.merkle) :=
  DropLoop.spec (X86.Code.F.Drop_7.placed h) DropLoop.merkle_ok hfree

/-- `<Vec<[Vec<[[u8; 32]; 2]>; 2]> as Drop>::drop`, each element's two vectors freed: its contract at its address in
the program, libc's `free` assumed. -/
theorem dropLoop_pairs [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Drop.offset) (DropLoop.Pre DropLoop.pairs) (DropLoop.Post DropLoop.pairs) :=
  DropLoop.spec (X86.Code.F.Drop.placed h) DropLoop.pairs_ok hfree

/-- The drop glue of `Vec<DeferredBytecodeClaim>`, each claim's vector then the outer buffer freed: its contract at its
address in the program, libc's `free` assumed. -/
theorem dropLoop_claims [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_4.offset) (DropLoop.Pre DropLoop.claims)
      (DropLoop.Post DropLoop.claims) :=
  DropLoop.spec (X86.Code.F.Ptr_drop_glue_4.placed h) DropLoop.claims_ok hfree

/-- The drop glue of `whir::ProverData`, a vector, then a `Vec<Vec<_>>`'s vectors and buffer freed: its contract at its
address in the program, libc's `free` assumed. -/
theorem dropLoop_proverData [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_19.offset) (DropLoop.Pre DropLoop.proverData)
      (DropLoop.Post DropLoop.proverData) :=
  DropLoop.spec (X86.Code.F.Ptr_drop_glue_19.placed h) DropLoop.proverData_ok hfree

end

end X86.Pilot
