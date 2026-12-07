/-
  LeanVM.Guest.B1.Sig.XmssSegK

  `main_loop2`'s templates copied with the fast forms of the library functions they call, for
  `XmssSegData`'s check.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegT
public import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.ListK
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.FormsK

/-!
# `main_loop2`'s templates on fast forms

A body's check (`kernel_rfl … on_copies`) evaluates its template. The kernel takes `++`,
`List.map` and `List.range` through their structural recursion, several steps per element, `if`
through `dite` and `Decidable.casesOn`, and `g^e` through `K`'s product, sixty-four steps on
`UInt64` lanes per product. `kernel_copy verbatim` copies the templates with these replaced by
their forms on the recursors and on words in `ℕ` (`ListK`, `B2C.mapR`, `FormsK`), each copy `X.kc`
with its equation `X.kc_eq : @X.kc = @X`. Each family's templates are copied in their own module,
so that a check rebuilds only when its own templates change.
-/

namespace LeanVM.Guest.B1.Sig

kernel_copy verbatim xSeg l2Pre l2Post within LeanVM.Guest.B1
  replace ListK.appendK_eq ListK.rangeK_eq B2C.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.B1.Sig
