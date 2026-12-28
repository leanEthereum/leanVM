/-
  LeanVM.Guest.CheckFast
  `Trie.setD` as the kernel evaluates it in fewer steps (`kernel_copy`), equal to it.
-/

module

public import LeanVM.Guest.Check
meta import LeanVM.Guest.KernelCopy

/-!
# `Trie.setD`, for the kernel

One copy of `Trie.setD` (`Trie.setD.kc`, `Trie.setD.kc_eq`), which the checks' copies take as
theirs: a definition is copied once, so that the modules holding copies can be imported together.
-/

namespace LeanVM.Core

@[expose] public section

kernel_copy Trie.setD within LeanVM.Core.Trie.setD
  unfold Trie.seq

end

end LeanVM.Core
