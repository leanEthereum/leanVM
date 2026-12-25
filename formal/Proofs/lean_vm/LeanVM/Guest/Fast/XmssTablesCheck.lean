module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.B1.Sig.XmssLinks

/-!
# leanXMSS's owner tables, checked

The literal tables of `Fast/XmssTables.lean` (`scripts/decoder-owners`) hold the owners of the names
leanXMSS's reader reads in the link's map `xMap`, by kernel evaluation of the decided check
(`xmssOwnB`: one pass over each table).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Core LeanVM.Guest.B1.Sig

public section

theorem xmssOwnB_xMap : xmssOwnB xMap xmssTabs = true := by decide +kernel

/-- **The tables hold `xMap`'s owners.** -/
theorem xmssOwn_xMap : XmssOwn xMap xmssTabs := xmssOwn_of xmssOwnB_xMap

end
end LeanVM.Guest.Fast
