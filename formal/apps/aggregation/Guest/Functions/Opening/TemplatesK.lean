/-
  Guest.Functions.Opening.TemplatesK

  The templates of `opening_queries`, its loops, `opening_first`, `level0_row` and `level0_rows`,
  copied with the fast forms of the library functions they call (`ListK`, `FormsK`), for the bodies'
  checks.
-/

module

public import Guest.Functions.Opening.Level0T
public import Guest.KernelCopy
public import Guest.ListK
public import Guest.BytecodeLevel.KernelList
public import Guest.FormsK

/-!
# The opening's templates on fast forms

`kernel_copy verbatim` copies the templates of `opening_queries` and `level0_row` (`Level0T`) as
`Whir/TemplatesK.lean` does `open_stacked`'s, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.Functions

-- `qFold`, `qMark` and `qWins` kept: the Whir and Bits copies copy them, and a module may import
-- those with this one (`KernelCopy.lean`: one copy module copies a shared definition)
kernel_copy verbatim l0RowT l0RowsT oqMainT oqLoop0T oqLoop1T oqFirstT within LeanVM.Guest.Functions
  keep qFold qMark qWins
  replace ListK.appendK_eq ListK.rangeK_eq BytecodeLevel.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.Functions
