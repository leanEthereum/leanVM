/-
  Guest.Functions.Tables.VerifyTables.FormsTie2

  Table 2's push and pull flushes are the guest's baked coordinate terms, by kernel evaluation
  of their canonical forms over `K`.
-/

module

public import Guest.Functions.Tables.VerifyTables.FormsTie0

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (canon refSideC FormC)

@[expose] public section

theorem vtTie02 : vtTieCheck (refSideC 2 .push) vtBTerms02 = true := by decide +kernel

theorem vtTie12 : vtTieCheck (refSideC 2 .pull) vtBTerms12 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
