/-
  LeanVM.Guest.B1.Digest.ChildListAt

  `child_claim_list_any`'s honest shape and words, for its placed completeness
  (`ChildListAtNP.lean`).
-/

module

public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.B1.Digest.ChildListDefs
import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Da.AtBase

/-!
# The walk by hinted indices, its shape

`anyHonest n` (`anyQ`, `anyCalls`, `anyBufs`): the honest shape of `child_claim_list_any` on `n`
records; `anyB fs n`: its words.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Memory
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB KidsDTB kidsFromInT_of_kidsDTB
  kidsBoundL Returns Kid DisjL Within disj_append regionsOk_of within_append LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul reads_of_memL
  regionL_of_mem)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

theorem regionL_append_left {L L' : Main.Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h1, h2⟩ := h; ⟨q, List.mem_append_left _ hq, h1, h2⟩

theorem regionL_append_right {L L' : Main.Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h1, h2⟩ := h; ⟨q, List.mem_append_right _ hq, h1, h2⟩

/-! ## The honest shape -/

/-- **`child_claim_list_any`'s words** on `n = 136a + 17b + c` claims: its frame, its chain buffer
`13 (a + b + 1)`, `child_claim_list_any_loop0` within `a` frames and its tail (its tail when not
entered), `child_claim_list_any_loop1` within `b` and its tail, `child_claim_list_last__L{c}` a leaf
within its frame. -/
def anyB (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  fs fn_idx% «child_claim_list_any» + 13 * (n / 136 + n % 136 / 17 + 1) +
    ((if n / 136 ≠ 0 then n / 136 * fs fn_idx% «child_claim_list_any_loop0» + fs (tailKey fn_idx% «child_claim_list_any_loop0») else fs
        (tailKey fn_idx% «child_claim_list_any_loop0»)) +
      ((if n % 136 / 17 ≠ 0 then n % 136 / 17 * fs fn_idx% «child_claim_list_any_loop1» + fs (tailKey fn_idx% «child_claim_list_any_loop1») else fs
          (tailKey fn_idx% «child_claim_list_any_loop1»)) +
        (fs (cclNames.getD (n % 17) 0) + 0)))

end
end LeanVM.Guest.B1.Digest
