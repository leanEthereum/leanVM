/-
  Guest.Functions.Tables.VerifyTables.FormsTie5

  Table 5's push and pull flushes are the guest's baked coordinate terms, by kernel evaluation
  of their canonical forms over `K`.
-/

module

public import Guest.Functions.Tables.VerifyTables.FormsData

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (canon refSideC FormC)

@[expose] public section

/-- The tie of a side's symbolic flushes and baked terms, as a boolean. -/
def vtTieCheck (spec : List (List FormC)) (baked : List (List (List (List ℕ × ℕ)))) : Bool :=
  decide (spec.length = baked.length) &&
    (List.zip spec baked).all fun p ↦ decide (p.1.length = p.2.length) &&
      (List.zip p.1 p.2).all fun q ↦ decide (canon q.1.termsK = canon (vtTermsK q.2))

theorem vtTie00 : vtTieCheck (refSideC 0 .push) vtBTerms00 = true := by decide +kernel

theorem vtTie10 : vtTieCheck (refSideC 0 .pull) vtBTerms10 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (canon refSideC FormC)

@[expose] public section

theorem vtTie05 : vtTieCheck (refSideC 5 .push) vtBTerms05 = true := by decide +kernel

theorem vtTie15 : vtTieCheck (refSideC 5 .pull) vtBTerms15 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
