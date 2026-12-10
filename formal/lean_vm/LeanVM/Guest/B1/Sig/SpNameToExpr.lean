/-
  LeanVM.Guest.B1.Sig.SpNameToExpr

  `LName` and `SphName` as expressions, for the links' elaborators.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public meta import LeanVM.Guest.B1.Sig.SphincsRef
public meta import Lean.ToExpr

/-!
# leanSPHINCS's names as expressions

The links of `sp_layer` and `verify_lean_sphincs` (`SpLayerLinks`, `SphincsLinks`) write their
maps and reference commands over `LName` and `SphName` as literals at elaboration.
-/

namespace LeanVM.Guest.B1.Sig

public meta section

deriving instance Lean.ToExpr for LName
deriving instance Lean.ToExpr for SphName

end
end LeanVM.Guest.B1.Sig
