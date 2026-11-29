/-
  Aggregation.Guest.Exact.SpWots.C0a

  `sp_wots`'s chunk `c0`, the statements before `value@865`'s: no computed hint and no call, by the kernel.
-/

module

public import Aggregation.Guest.Exact.Atoms
public import Aggregation.Guest.Pack.sp_wots.Core5

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

public section

theorem sp_wots_c0a : Stmt.atomsAll (fun a => !isComputed a) (Fn.«sp_wots».core.c0.take 51) = true ∧
    Stmt.blockCallees (Fn.«sp_wots».core.c0.take 51) = [] := by
  decide +kernel

end
end LeanVM.Guest.Memory
