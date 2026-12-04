/-
  LeanVM.Guest.CheckFast
  `Check.setF` as the kernel evaluates it in fewer steps (`kernel_copy`), equal to it.
-/

module

public import LeanVM.Guest.Check
meta import LeanVM.Guest.KernelCopy

/-!
# `setF`, for the kernel

One copy of `Check.setF` (`setF.kc`, `setF.kc_eq`), which the emitter's and the frame walk's copies take by
`kernel_copy`'s `replace`: a definition is copied once, so that the modules holding copies can be imported together.
-/

namespace LeanVM.Guest.Check

@[expose] public section

kernel_copy setF within LeanVM.Guest.Check.setF
  unfold Exec.Trie.seq

end

end LeanVM.Guest.Check
