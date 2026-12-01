module

public import X86.Auto.PfxTail
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# `keccak256::path_fold` (leanXMSS's `layer_root`) in the program

`Keccak256_path_fold_f50d39a1`: the root of a 16-entry path by `th` at each node (`Pfx.spec` at its address), `th`'s
contract (`xmssTh`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `path_fold(leaf, e, path, visit, node)` of leanXMSS's `layer_root` on its bottom layer: the output is the root
(`Pfx.rootOf`), only the stack, the leaf's block and the output written. -/
theorem pathFoldXmss [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_path_fold_f50d39a1.offset) X86.Auto.Pfx.PreV X86.Auto.Pfx.PostV :=
  X86.Auto.Pfx.spec (X86.Code.F.Keccak256_path_fold_f50d39a1.placed h)
    (Spec.at_entry (X86.Code.F.Hash_th_f3ef5305.placed h) X86.Code.F.Hash_th_f3ef5305.entry_at (xmssTh h))

end

end X86.Pilot
