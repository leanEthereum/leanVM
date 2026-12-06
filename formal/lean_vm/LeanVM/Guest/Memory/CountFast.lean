/-
  LeanVM.Guest.Memory.CountFast

  The count families' walks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopIdx
public import LeanVM.Guest.ListK
public import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy

/-!
# The count families' walks, for the kernel

`Memory/GuestCnt` and `Memory/GuestWords` (`scripts/count/gen.py`) decide a range's checks (`Res.chkVT`, `Res.chkST`
over `walkOk`) and a cut's run (`runS` of `Res.stepVK` or `Res.stepSK`) on their copies (`kernel_copy`,
`LeanVM.Guest.KernelCopy`), each equal to its original (`Res.chkVT.kc_eq`, `runS.kc_eq`, …).
-/

namespace LeanVM.Guest.Memory

@[expose] public section

kernel_copy walkOk runS Res.chkVT Res.chkST Res.stepVK Res.stepSK AccV.addK Acc.addK
  within LeanVM.Guest.Memory LeanVM.Guest.Res
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul instMulNat
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq Check.setF.kc_eq
  lift_lambdas 8

end

end LeanVM.Guest.Memory
