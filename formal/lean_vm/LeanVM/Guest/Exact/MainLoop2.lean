/-
  LeanVM.Guest.Exact.MainLoop2

  `main_loop2`'s computed hints are the leaf index's windows of the inlined leanXMSS check
  (`Sig.xWinAtoms`), by the kernel.
-/

module

public import LeanVM.Guest.Pack.main_loop2.Core
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.Exact.Atoms

/-!
# `main_loop2`'s computed hints

`main_loop2` inlines `verify_lean_xmss`, whose only computed hints are the leaf index's windows in
the exponent (`hint_windows_exponent`): window `w < 4` of `his[w]`, `8` bits; the top window, `4`
bits of `his[4]`; the leaf's side, bit `0` of `his[0]` (`xWinAtoms`). `xPinned`: every other
computed hint is pinned by the next atom; there is none.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The windows hints**: `windows[w]` of `his[w]`, `8` bits for `w < 4`; `windows[4]`, `4` bits
of `his[4]`; `windows[5]`, bit `0` of `his[0]`. -/
def xWinAtoms : List Atom :=
  [.hint (.windowsExp (.n (val% «main_loop2» "his[4]")) 0 4 1 (.stack [.n (val% «main_loop2» "windows[4]")])),
    .hint (.windowsExp (.n (val% «main_loop2» "his[0]")) 0 8 1 (.stack [.n (val% «main_loop2» "windows[0]")])),
    .hint (.windowsExp (.n (val% «main_loop2» "his[1]")) 0 8 1 (.stack [.n (val% «main_loop2» "windows[1]")])),
    .hint (.windowsExp (.n (val% «main_loop2» "his[2]")) 0 8 1 (.stack [.n (val% «main_loop2» "windows[2]")])),
    .hint (.windowsExp (.n (val% «main_loop2» "his[3]")) 0 8 1 (.stack [.n (val% «main_loop2» "windows[3]")])),
    .hint (.windowsExp (.n (val% «main_loop2» "his[0]")) 0 1 1 (.stack [.n (val% «main_loop2» "windows[5]")]))]

/-- **`main_loop2`'s computed hints are the windows hints**: every other is pinned by the next atom
(it has none). -/
theorem xPinned : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ xWinAtoms)) pinsInverse
    (Fn.«main_loop2».core).body = true := by
  decide +kernel

end
end LeanVM.Guest.B1.Sig
