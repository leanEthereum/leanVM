/-
  Guest.Functions.Tables.VerifyTables.FormsTie3

  Table 3's push and pull flushes are the guest's baked coordinate terms, by kernel evaluation
  of their canonical forms over `K`.
-/

module

public import Guest.Functions.Tables.VerifyTables.FormsTie0

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (canon refSideC FormC)

@[expose] public section

theorem vtTie03 : vtTieCheck (refSideC 3 .push) vtBTerms03 = true := by decide +kernel

theorem vtTie13 : vtTieCheck (refSideC 3 .pull) vtBTerms13 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
