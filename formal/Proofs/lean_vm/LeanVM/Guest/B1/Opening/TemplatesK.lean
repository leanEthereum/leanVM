/-
  LeanVM.Guest.B1.Opening.TemplatesK

  The templates of `opening_queries`, its loops, `opening_first`, `level0_row` and `level0_rows`,
  copied with the fast forms of the library functions they call (`Sig.XmssSegK`), for the bodies'
  checks.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.ListK
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.FormsK

/-!
# The opening's templates on fast forms

`kernel_copy verbatim` copies the templates of `opening_queries` and `level0_row` (`Level0T`) as
`Sig/XmssSegK.lean` does `main_loop2`'s, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Core

-- `qFold`, `qMark` and `qWins` kept: the Whir and Bits copies copy them, and a module may import
-- those with this one (`KernelCopy.lean`: one copy module copies a shared definition)
kernel_copy verbatim l0RowT l0RowsT oqMainT oqLoop0T oqLoop1T oqFirstT within LeanVM.Guest.B1
  keep qFold qMark qWins
  replace ListK.appendK_eq ListK.rangeK_eq B2C.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.B1
