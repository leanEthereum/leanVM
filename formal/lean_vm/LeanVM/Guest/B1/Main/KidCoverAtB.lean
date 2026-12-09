/-
  LeanVM.Guest.B1.Main.KidCoverAtB

  A child's statement digest within bounds before the memory (`CompleteAtDTB`): the pure
  `statement_digest` within its static bound. Same proof as `KidCoverAt`.
-/

module

import LeanVM.Guest.B1.Main.KidCoverAt
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.Size
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Digest.Interface

/-!
# A child's statement digest, bounded

`statement_completeAtB` from a `TotalLe` bound.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB Returns completeAt_of_rel_pureBat)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`statement_digest` within its static bound.** -/
theorem statement_completeAtB {κ : ℕ} {Lin : Layout} {args rets : List E} (SB : FnId → ℕ)
    (hT : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    (h : ∀ rd, rd.free = true → MemL rd Lin → MeaningStatementDigest rd args rets) :
    CompleteAtDTB fs cert κ fn_idx% «statement_digest» Lin args (Returns rets) (fun _ => True)
      (SB fn_idx% «statement_digest») :=
  (completeAt_of_rel_pureBatF sd_pure (List.mem_singleton_self _)
    (fun rd hf hm => statement_digest_complete rd args rets (h rd hf hm)) κ
    (fun rd t hn hv hb => hT rd t _ _ hn hv hb)).toDTB

end
end LeanVM.Guest.B1.Main
