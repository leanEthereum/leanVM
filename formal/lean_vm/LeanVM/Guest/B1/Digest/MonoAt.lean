/-
  LeanVM.Guest.B1.Digest.MonoAt

  `child_claim_list_mono`'s honest shape and words, for its placed completeness (`MonoAtNP.lean`).
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.B1.Digest.ChildMono
import LeanVM.Guest.B1.Da.Interface
import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Da.AtBase

/-!
# The gap walk, its shape

`monoHonest n` (`monoQ`, `monoCalls`, `monoBufs`): the honest shape of `child_claim_list_mono` on
`n` claims; `monoB fs n`: its words.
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

/-! ## The honest shape -/

/-- **`child_claim_list_mono`'s words** on `n = 136a + 17b + c` claims: its frame, its chain
buffer `15 (a + b + 1)`, `child_claim_list_mono_loop0` within `a` frames and its tail (its tail when
not entered), `child_claim_list_mono_loop1` within `b` and its tail, `child_claim_list_mono_last__L{c}` a leaf
within its frame. -/
def monoB (fs : FnId → ℕ) (n : ℕ) : ℕ :=
  fs fn_idx% «child_claim_list_mono» + 15 * (n / 136 + n % 136 / 17 + 1) +
    ((if n / 136 ≠ 0 then n / 136 * fs fn_idx% «child_claim_list_mono_loop0» + fs (tailKey fn_idx% «child_claim_list_mono_loop0») else fs
        (tailKey fn_idx% «child_claim_list_mono_loop0»)) +
      ((if n % 136 / 17 ≠ 0 then n % 136 / 17 * fs fn_idx% «child_claim_list_mono_loop1» + fs (tailKey fn_idx% «child_claim_list_mono_loop1») else
          fs (tailKey fn_idx% «child_claim_list_mono_loop1»)) +
        (fs (mlNames.getD (n % 17) 0) + 0)))

theorem mono136_find : coreProgram.find? fn_idx% «child_claim_list_mono_loop0» =
    some (coreProgram.getD idx% «child_claim_list_mono_loop0» default) := mono136_idx

theorem mono17_find : coreProgram.find? fn_idx% «child_claim_list_mono_loop1» =
    some (coreProgram.getD idx% «child_claim_list_mono_loop1» default) := mono17_idx

end
end LeanVM.Guest.B1.Digest
