/-
  LeanVM.Guest.CoreMode.HeapLocFast

  The lean heap items' checks and the heap check with calls as the kernel evaluates them in fewer steps
  (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocPre
public import LeanVM.Guest.ListK
public import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.CoreMode.HeapLocK

/-!
# The lean heap items' checks, for the kernel

The `GenHL` modules decide the items (`itemsK`), the walk's pieces (`pieceOkK`, `walkOkK`) and the entry checks
(`preBodyF`, `preLoopE`, a split's `splitPreF`), the core route's and `GenW` modules the heap check with calls
(`heapOkC`, `heapOkC1`, a window's `chkC` and `endsRet`), on their copies (`kernel_copy`,
`LeanVM.Guest.KernelCopy`): the projection functions as projections, the `casesOn`s, matchers, `cond`, `&&` and `||`
as their recursors, the results beta-reduced. Each check's copy is equal to it (`itemsK.kc_eq`, `pieceOkK.kc_eq`,
…).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Core

@[expose] public section

kernel_copy itemsK pieceOkK walkOkK preBodyF preLoopE splitPreF heapOkC heapOkC1 chkC endsRet
    within LeanVM.Guest.CoreMode LeanVM.Guest.Local
  unfold Local.bindO Option.getD List.isEmpty fld HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul
    instMulNat
  rebuild WS Cn Cur Fr
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq
  lift_lambdas 8

end

end LeanVM.Guest.CoreMode.HLoc
