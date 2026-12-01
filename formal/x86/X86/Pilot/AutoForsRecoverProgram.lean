module

public import X86.Auto.FRecZ
public import X86.Pilot.AutoPathFoldFProgram
public import X86.Pilot.AutoThSVProgram
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# `fors_recover` of `lean_sphincs_hints` in the program

`Fors_fors_recover_532f93ae`: the key of the FORS opening at 24 leaves, each tree's root by `th` and `path_fold`, the
hints at R9 holding the 240 nodes' children pushed (`Auto.FRec.spec` at its address). `th` by `hashTh` at its label,
`path_fold` by `pathFoldFV` at its label, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- **`fors_recover(pk_seed, idx, leaves, opening, visit)` of `lean_sphincs_hints`** with the hints at R9: the output
is the FORS key (`Auto.FRec.keyF`), the hints hold the 240 pushes (`Auto.FRec.hintsC` at 24), the stack and the output
written. -/
theorem forsRecoverV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Fors_fors_recover_532f93ae.offset) (X86.Auto.FRec.PreV hs)
      (X86.Auto.FRec.PostV hs) :=
  X86.Auto.FRec.spec (X86.Code.F.Fors_fors_recover_532f93ae.placed h)
    (Spec.at_entry (X86.Code.F.Hash_th_f887c0e6.placed h) X86.Code.F.Hash_th_f887c0e6.entry_at (hashTh h))
    (fun hs' => Spec.at_entry (X86.Code.F.Keccak256_path_fold_ec9af614.placed h)
      X86.Code.F.Keccak256_path_fold_ec9af614.entry_at (pathFoldFV h hlibc hsz hs')) hs

end

end X86.Pilot
