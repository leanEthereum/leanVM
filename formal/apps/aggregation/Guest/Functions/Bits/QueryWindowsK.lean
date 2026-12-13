/-
  Guest.Functions.Bits.QueryWindowsK

  `decode_query_windows`'s template copied with the fast forms of the library functions it calls
  (`ListK`, `FormsK`), for the bodies' checks.
-/

module

public import Guest.Functions.Bits.QueryWindowsT
public import Guest.KernelCopy
public import Guest.ListK
public import Guest.BytecodeLevel.KernelList
public import Guest.FormsK

/-!
# `decode_query_windows`'s template on fast forms

`kernel_copy verbatim` copies `qwBody` (`QueryWindowsT`) as `Whir/TemplatesK.lean` does `open_stacked`'s
templates, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.Functions

kernel_copy verbatim qwBody within LeanVM.Guest.Functions
  replace ListK.appendK_eq ListK.rangeK_eq BytecodeLevel.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.Functions
