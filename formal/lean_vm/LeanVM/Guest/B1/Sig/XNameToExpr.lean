/-
  LeanVM.Guest.B1.Sig.XNameToExpr

  `XName` as an expression, for the links' elaborators.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public meta import LeanVM.Guest.B1.Sig.XmssRef
public meta import Lean.ToExpr

/-!
# `XName` as an expression

The links of `verify_lean_xmss` and `sp_layer` (`XmssLinks`, `SpLayerLinks`) write their reference
commands over `XName` as literals at elaboration; both read this one instance.
-/

namespace LeanVM.Guest.B1.Sig

public meta section

deriving instance Lean.ToExpr for XName

end
end LeanVM.Guest.B1.Sig
