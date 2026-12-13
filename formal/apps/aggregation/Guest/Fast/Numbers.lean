module

public import Guest.BytecodeLevel.KernelList

/-!
# Template positions, as numbers

The definitions the literal tables of `Fast/{Xmss,Sphincs,Whir}Tables.lean` are checked against, with no statement
built: a table's entries (`offAt`). The checks import these and the templates alone
(`Fast/Firewall.lean`).
-/

namespace LeanVM.Guest.Fast

@[expose] public section

/-! ## Tables -/

/-- Entry `k` of row `r`. -/
def offAt (tab : List (List Nat)) (r k : Nat) : Nat := (tab.getD r []).getD k 0

/-- `offAt` through a drop by the count: a check reading a row at each `k` in turn walks it once,
the kernel caching each suffix. -/
noncomputable def offAtR (tab : List (List Nat)) (r k : Nat) : Nat := (BytecodeLevel.dropR (tab.getD r []) k).headD 0

theorem offAtR_eq (tab : List (List Nat)) (r k : Nat) : offAtR tab r k = offAt tab r k := by
  simp only [offAtR, offAt, BytecodeLevel.dropR_eq, List.headD_eq_head?_getD, List.head?_drop,
    List.getD_eq_getElem?_getD]

end
end LeanVM.Guest.Fast
