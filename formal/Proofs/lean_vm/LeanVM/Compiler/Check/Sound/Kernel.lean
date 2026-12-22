/-
  LeanVM.Compiler.Check.Sound.Kernel

  The soundness check on its kernel copies.
-/

module

public import LeanVM.Compiler.Check.Sound.Pieces
public import LeanVM.Guest.KernelCopy
public import LeanVM.KernelRfl
import all LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Check
import all LeanVM.Compiler.Check.Sound.Pieces

/-!
# The soundness check, copied for the kernel

`kernel_copy` proves each copy `d.kc` equal to its original (`d.kc_eq`). The generated modules evaluate the copies.
-/

namespace LeanVM.Compiler.CheckT

open LeanVM.Compiler.CheckS

public section

kernel_copy chkBT chkArmsT pieceEnd within LeanVM.Compiler.CheckT LeanVM.Compiler.CheckS
  unfold Option.bind List.isEmpty Option.isSome
  lift_lambdas 8

end
end LeanVM.Compiler.CheckT
