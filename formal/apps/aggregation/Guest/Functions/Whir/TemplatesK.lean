/-
  Guest.Functions.Whir.TemplatesK

  `open_stacked`'s templates and its helpers', copied with the fast forms of the library functions
  they call (`ListK`, `FormsK`), for the bodies' checks and the arms' (`Place.ArmK`).
-/

module

public import Guest.Functions.Whir.SlowT
public import Guest.KernelCopy
public import Guest.ListK
public import Guest.BytecodeLevel.KernelList
public import Guest.FormsK

/-!
# `open_stacked`'s templates on fast forms

`kernel_copy verbatim` copies the templates of `open_stacked` and its helpers (`SlowT`) with `++`,
`List.map`, `List.range`, `if` and `g^e` replaced by their fast forms (`ListK`, `BytecodeLevel.mapR`,
`FormsK`), each copy `X.kc` with `X.kc_eq : @X.kc = @X`, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.Functions.Whir

kernel_copy verbatim osBody ffBody ffLoopBody lpBody lpLoopBody lqBody lrBody lrLoop1Body
  lrLoop2Body lrpBody lrpLoopBody lrsBody lrsLoop1Body lrsLoop2Body lsumBody rqsBody
  within LeanVM.Guest.Functions
  replace ListK.appendK_eq ListK.rangeK_eq BytecodeLevel.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.Functions.Whir
