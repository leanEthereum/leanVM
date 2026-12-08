/-
  LeanVM.Guest.B1.Sig.SphincsLinksOwn

  `verify_sig_lean_sphincs`'s link, its owners: distinct, the parameters, the values the decoder reads.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsLinks
-- Read by the pieces; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Ref

public section

/-- No two values own one name. -/
theorem sph_distinct : distinct sphMap.ent 0 = true := by
  -- the chunks joined by the recursor, not `List.flatten`'s structural recursion
  rw [Map.ent, ← Core.flatR_eq]
  decide +kernel

/-- The parameters are the reference function's, owning their names, and the first piece starts
from the values they leave known. -/
theorem sph_params :
    sphMap.uses 0 Fn.«verify_sig_lean_sphincs».core.params = some (sphKs.getD 0 0) ∧
      Tm.eqbs (Fn.«verify_sig_lean_sphincs».core.params.map sphMap.h)
        (sphincsRef.params.map .v) = true := by
  decide +kernel

/-- The decoder's values own their names. -/
theorem sph_owners : ownersAt sphMap sphPositions = true := by decide +kernel

end
end LeanVM.Guest.B1.Sig
