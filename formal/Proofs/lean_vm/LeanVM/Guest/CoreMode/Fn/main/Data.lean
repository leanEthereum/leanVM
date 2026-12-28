/-
  LeanVM.Guest.CoreMode.Fn.main.Data

  `main`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of the counts of slots its children's loop
  carries.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.AggregationNode
public import LeanVM.Core
public meta import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.CoreMode.Own.main

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **The bounds of the children's loop's counts of slots**, `lx_slots_g`, `lean_sphincs_slots_g` and `pc_slots_g`:
each a product of two addresses of the memory. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «main_loop7», 4, 0, 8589934592), (fn_idx% «main_loop7», 6, 0, 8589934592),
    (fn_idx% «main_loop7», 8, 0, 8589934592)]

end

end LeanVM.Guest.CoreMode.Own.main
