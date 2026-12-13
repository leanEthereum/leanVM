/-
  Guest.Functions.Main.KidCoverAtB

  A child's statement digest within bounds before the memory (`CompleteAtDTB`): the pure
  `statement_digest` within its static bound. Same proof as `KidCoverAt`.
-/

module

import Guest.Functions.Main.KidCoverAt
public import Guest.CompletenessBounds.Bounded
public import Guest.Memory.Size
public import Guest.Data.NameStrings
public import Guest.Functions.Digest.Interface

/-!
# A child's statement digest, bounded

`statement_completeAtB` from a `TotalLe` bound.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDTB Returns completeAt_of_rel_pureBat)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`statement_digest` within its static bound.** -/
theorem statement_completeAtB {κ : ℕ} {Lin : Layout} {args rets : List E} (SB : FnId → ℕ)
    (hT : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    (h : ∀ rd, MemL rd Lin → MeaningStatementDigest rd args rets) :
    CompleteAtDTB fs cert κ fn_idx% «statement_digest» Lin args (Returns rets) (fun _ => True)
      (SB fn_idx% «statement_digest») :=
  (completeAt_of_rel_pureBat sd_pure (List.mem_singleton_self _)
    (fun rd hm => statement_digest_complete rd args rets (h rd hm)) κ
    (fun rd t hn hv hb => hT rd t _ _ hn hv hb)).toDTB

end
end LeanVM.Guest.Functions.Main
