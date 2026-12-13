/-
  Guest.Functions.Sig.XNameToExpr

  `XName` as an expression, for the links' elaborators.
-/

module

public import Guest.Functions.Sig.XmssRef
public meta import Guest.Functions.Sig.XmssRef
public meta import Lean.ToExpr

/-!
# `XName` as an expression

The links of `verify_lean_xmss` (`XmssLinks`) write their reference commands over `XName` as
literals at elaboration.
-/

namespace LeanVM.Guest.Functions.Sig

public meta section

deriving instance Lean.ToExpr for XName

end
end LeanVM.Guest.Functions.Sig
