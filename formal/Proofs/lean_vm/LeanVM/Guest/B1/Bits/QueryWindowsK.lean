/-
  LeanVM.Guest.B1.Bits.QueryWindowsK

  `decode_query_windows`'s template copied with the fast forms of the library functions it calls
  (`Sig.XmssSegK`), for the bodies' checks.
-/

module

public import LeanVM.Guest.B1.Bits.QueryWindowsT
public import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.ListK
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.FormsK

/-!
# `decode_query_windows`'s template on fast forms

`kernel_copy verbatim` copies `qwBody` (`QueryWindowsT`) as `Sig/XmssSegK.lean` does `main_loop2`'s
templates, for `kernel_rfl … on_copies`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Core

kernel_copy verbatim qwBody within LeanVM.Guest.B1
  replace ListK.appendK_eq ListK.rangeK_eq B2C.mapR_eq_map FormsK.ite_eq FormsK.gpow_eq
    FormsK.addressOfIndex_eq

end LeanVM.Guest.B1
