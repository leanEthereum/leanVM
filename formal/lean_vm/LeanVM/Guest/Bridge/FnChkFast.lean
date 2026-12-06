/-
  LeanVM.Guest.Bridge.FnChkFast

  A function's bridge checks as the kernel evaluates them in fewer steps (`kernel_copy`), equal to them.
-/

module

public import LeanVM.Guest.Bridge.FnChk
public import LeanVM.Guest.ListK
public import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy

/-!
# A function's bridge checks, for the kernel

`bridge_chk%` (`Bridge/ChkLit.lean`) decides `fnChkK` on its copy (`kernel_copy`, `LeanVM.Guest.KernelCopy`), equal
to it (`fnChkK.kc_eq`): the projection functions as projections, the `casesOn`s, matchers, `cond`, `&&` and `||` as
their recursors and the instances of `+` and `*` on `ℕ` unfolded, the results beta-reduced.
-/

namespace LeanVM.Guest.Bridge

@[expose] public section

kernel_copy fnChkK within LeanVM.Guest.Bridge LeanVM.Guest.CoreMode LeanVM.Guest.B2C
  keep bufsJumpsK B2C.allR B2C.anyR mergeP spanP blockAtR cntL cntS cntA blockM callsSpS callsSpL callsSpA noRet
    noRetArms blockAll armsAll witDestK
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul instMulNat
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq Check.setF.kc_eq
  lift_lambdas 8

end

end LeanVM.Guest.Bridge
