/-
  Aggregation.Guest.Local.ColsSpec

  What the shared columns' fields mean, from the checks of their sources.
-/

module

public import Aggregation.Guest.Local.Cols
public import Aggregation.Guest.Local.JustSound

/-!
# What the shared columns mean

The shared tables (`Cols.lean`) are functions of a compiled function's certificates. What their
fields say of the function, beyond their source, is what the source's checks proved: ALIGN's, from
the code lanes' check (`LCert.LanesSpec`), here.
-/

namespace LeanVM.Guest.Local.Cols

public section

/-- **What ALIGN says** of an offset of the code, once its lanes are the code's
(`LCert.LanesSpec`, from the local check's `codeOk`): the run holding `o` has block `aBid`, and
`[aCs, aCe)` is that block's code range. -/
theorem alignData_spec {D : LCert} {code : List OffsetInstruction} (h : D.LanesSpec code) {o : ℕ}
    (ho : o < code.length) : ∃ r, D.lay.InRun r o ∧ aBid (alignData D o) = (D.lay.run r).b ∧
      aCs (alignData D o) = (D.lay.blk (aBid (alignData D o))).cs ∧
      aCe (alignData D o) = (D.lay.blk (aBid (alignData D o))).ce := by
  obtain ⟨ins, hins⟩ : ∃ ins, code[o]? = some ins := ⟨code[o], List.getElem?_eq_getElem ho⟩
  obtain ⟨-, r, hr, hb, hcs, hce⟩ := h.2 o ins hins
  rw [alignData_bid, alignData_cs, alignData_ce, hb]
  exact ⟨r, hr, rfl, hcs, hce⟩

end

end LeanVM.Guest.Local.Cols
