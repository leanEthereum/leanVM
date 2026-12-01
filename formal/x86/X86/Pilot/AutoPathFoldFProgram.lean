module

public import X86.Auto.PfFZ
public import X86.Pilot.AutoHintsPushVProgram
public import X86.Pilot.AutoThSVProgram
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# `keccak256::path_fold` of leanSPHINCS's `fors_recover` with the hint pusher in the program

`Keccak256_path_fold_ec9af614`: the root of a FORS tree's ten-entry path by `th` at each node, each node's two
children pushed onto stream `sp_fors_nodes` of the hints (`Auto.PfF.spec` at its address). `Hints::push` by its
contract as views (`hintsPushVL`), `th` by `hashTh` at its label, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- **`path_fold(leaf, s, path, &mut visit, node)` of `fors_recover`** with the hints at R8 (`Hints::push`):
the output is the root (`Auto.PfF.rootOf`), the hints hold the ten entries pushed (`Auto.PfF.hintsOf`), the stack,
the leaf's block and the output written. -/
theorem pathFoldFV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hsz : 0 < AllocModel.size) (hs : List ADCallees.Strm) :
    Spec (Host.addrOf X86.Code.F.Keccak256_path_fold_ec9af614.offset) (X86.Auto.PfF.PreV hs)
      (X86.Auto.PfF.PostV hs) :=
  X86.Auto.PfF.spec (X86.Code.F.Keccak256_path_fold_ec9af614.placed h) hlibc
    (fun hs' => hintsPushVL h hlibc hsz (K := 1088) (by omega) hs')
    (Spec.at_entry (X86.Code.F.Hash_th_f887c0e6.placed h) X86.Code.F.Hash_th_f887c0e6.entry_at (hashTh h)) hs

end

end X86.Pilot
