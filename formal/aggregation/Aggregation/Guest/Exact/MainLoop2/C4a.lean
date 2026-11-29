/-
  Aggregation.Guest.Exact.MainLoop2.C4a

  `main_loop2`'s chunk `c4`, its first three statements: no computed hint, and no callee but `main_loop2` itself, by the kernel.
-/

module

public import Aggregation.Guest.Exact.Atoms
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Pack.main_loop2.Core23

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

public section

theorem main_loop2_c4a : Stmt.atomsAll (fun a => !isComputed a) (Fn.«main_loop2».core.c4.take 3) = true ∧
    (Stmt.blockCallees (Fn.«main_loop2».core.c4.take 3)).all (· == fn_idx% «main_loop2») = true := by
  decide +kernel

end
end LeanVM.Guest.Memory
