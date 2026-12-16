/-
  LeanVM.Guest.B1.Digest.MonoDefs

  The names of `child_claim_list_mono_last`'s specializations.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.Data.NameStrings

/-!
# `child_claim_list_mono_last`'s specializations

`child_claim_list_mono_last(rec, region, mark, limit_g, k)` is specialized on the claims left
`k < CLAIM_GROUP`: `child_claim_list_mono_last__L{k}`, listed at `k` (`mlNames`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core

@[expose] public section

/-- **The names of `child_claim_list_mono_last`'s specializations**: `child_claim_list_mono_last__L{k}` at
`k`. -/
def mlNames : List FnId :=
  [fn_idx% «child_claim_list_mono_last__L0», fn_idx% «child_claim_list_mono_last__L1»,
    fn_idx% «child_claim_list_mono_last__L2», fn_idx% «child_claim_list_mono_last__L3»,
    fn_idx% «child_claim_list_mono_last__L4», fn_idx% «child_claim_list_mono_last__L5»,
    fn_idx% «child_claim_list_mono_last__L6», fn_idx% «child_claim_list_mono_last__L7»,
    fn_idx% «child_claim_list_mono_last__L8», fn_idx% «child_claim_list_mono_last__L9»,
    fn_idx% «child_claim_list_mono_last__L10», fn_idx% «child_claim_list_mono_last__L11»,
    fn_idx% «child_claim_list_mono_last__L12», fn_idx% «child_claim_list_mono_last__L13»,
    fn_idx% «child_claim_list_mono_last__L14», fn_idx% «child_claim_list_mono_last__L15»,
    fn_idx% «child_claim_list_mono_last__L16»]

end
end LeanVM.Guest.B1.Digest
