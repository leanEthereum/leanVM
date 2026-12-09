module

public import LeanVM.Guest.B1.Sig.WotsT

/-!
# Template positions, as numbers

The definitions the literal tables of `Fast/*Tables.lean` are read and checked by, with no
statement built: a table's entries (`offAt`, `offAtR`). The checks import these and the templates
alone (`Fast/Firewall.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Guest.B1.Sig

@[expose] public section

/-! ## Tables -/

/-- Entry `k` of row `r`. -/
def offAt (tab : List (List ℕ)) (r k : ℕ) : ℕ := (tab.getD r []).getD k 0

/-- `offAt` through a drop by the count: a check reading a row at each `k` in turn walks it once,
the kernel caching each suffix. -/
noncomputable def offAtR (tab : List (List ℕ)) (r k : ℕ) : ℕ := (B2C.dropR (tab.getD r []) k).headD 0

theorem offAtR_eq (tab : List (List ℕ)) (r k : ℕ) : offAtR tab r k = offAt tab r k := by
  simp only [offAtR, offAt, B2C.dropR_eq, List.headD_eq_head?_getD, List.head?_drop,
    List.getD_eq_getElem?_getD]

end
end LeanVM.Guest.Fast
