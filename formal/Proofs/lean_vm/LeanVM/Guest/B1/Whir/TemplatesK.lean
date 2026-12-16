/-
  LeanVM.Guest.B1.Whir.TemplatesK

  `open_stacked`'s templates and its helpers', copied with the fast forms of the library functions
  they call (`Sig.XmssSegK`), for the bodies' checks and the arms' (`Place.ArmK`).
-/

module

public import LeanVM.Guest.B1.Whir.SlowT
public import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.ListK
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.FormsK

/-!
# `open_stacked`'s templates on fast forms

`kernel_copy verbatim` copies the templates of `open_stacked` and its helpers (`SlowT`) as
`Sig/XmssSegK.lean` does `main_loop2`'s: `++`, `List.map`, `List.range`, `if` and `g^e` replaced by
their fast forms, each copy `X.kc` with `X.kc_eq : @X.kc = @X`, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.B1.Whir

kernel_copy verbatim osBody ffBody ffLoopBody lpBody lpLoopBody lqBody lrBody lrLoop1Body
  lrLoop2Body lrpBody lrpLoopBody lrsBody lrsLoop1Body lrsLoop2Body lsumBody rqsBody
  within LeanVM.Guest.B1
  replace ListK.appendK_eq ListK.rangeK_eq B2C.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.B1.Whir
