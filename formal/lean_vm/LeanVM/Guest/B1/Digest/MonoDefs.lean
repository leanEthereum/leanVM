/-
  LeanVM.Guest.B1.Digest.MonoDefs

  The names of `child_claim_list_mono_last`'s specializations.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.Data.NameStrings

/-!
# `child_claim_list_mono_last`'s specializations

`child_claim_list_mono_last(rec, cov, ent, region, mark, limit_g, k, fresh)` is specialized on the
claims left `k < CLAIM_GROUP` and on `fresh`: `child_claim_list_mono_last__L{k}_L{f}`, listed at
`17 f + k` (`mlNames`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest.Core

@[expose] public section

/-- **The names of `child_claim_list_mono_last`'s specializations**: `child_claim_list_mono_last__L{k}_L{f}` at
`17 f + k`. -/
def mlNames : List FnId :=
  [fn_idx% «child_claim_list_mono_last__L0_L0», fn_idx% «child_claim_list_mono_last__L1_L0»,
    fn_idx% «child_claim_list_mono_last__L2_L0», fn_idx% «child_claim_list_mono_last__L3_L0»,
    fn_idx% «child_claim_list_mono_last__L4_L0», fn_idx% «child_claim_list_mono_last__L5_L0»,
    fn_idx% «child_claim_list_mono_last__L6_L0», fn_idx% «child_claim_list_mono_last__L7_L0»,
    fn_idx% «child_claim_list_mono_last__L8_L0», fn_idx% «child_claim_list_mono_last__L9_L0»,
    fn_idx% «child_claim_list_mono_last__L10_L0», fn_idx% «child_claim_list_mono_last__L11_L0»,
    fn_idx% «child_claim_list_mono_last__L12_L0», fn_idx% «child_claim_list_mono_last__L13_L0»,
    fn_idx% «child_claim_list_mono_last__L14_L0», fn_idx% «child_claim_list_mono_last__L15_L0»,
    fn_idx% «child_claim_list_mono_last__L16_L0», fn_idx% «child_claim_list_mono_last__L0_L1»,
    fn_idx% «child_claim_list_mono_last__L1_L1», fn_idx% «child_claim_list_mono_last__L2_L1»,
    fn_idx% «child_claim_list_mono_last__L3_L1», fn_idx% «child_claim_list_mono_last__L4_L1»,
    fn_idx% «child_claim_list_mono_last__L5_L1», fn_idx% «child_claim_list_mono_last__L6_L1»,
    fn_idx% «child_claim_list_mono_last__L7_L1», fn_idx% «child_claim_list_mono_last__L8_L1»,
    fn_idx% «child_claim_list_mono_last__L9_L1», fn_idx% «child_claim_list_mono_last__L10_L1»,
    fn_idx% «child_claim_list_mono_last__L11_L1», fn_idx% «child_claim_list_mono_last__L12_L1»,
    fn_idx% «child_claim_list_mono_last__L13_L1», fn_idx% «child_claim_list_mono_last__L14_L1»,
    fn_idx% «child_claim_list_mono_last__L15_L1», fn_idx% «child_claim_list_mono_last__L16_L1»]

end
end LeanVM.Guest.B1.Digest
