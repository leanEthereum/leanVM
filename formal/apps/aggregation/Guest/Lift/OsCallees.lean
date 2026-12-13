/-
  Guest.Lift.OsCallees

  `open_stacked`'s callees complete in the uniform placed form, on the regions they load:
  `CompleteRelRegD`, from each callee's `Rel`-level meaning and a kernel check of its body.
-/

module

public import Guest.Lift.RegD
import Guest.Functions.Merkle.CapLinksAll
import Guest.Functions.Eq.FoldFinal
import Guest.Functions.Whir.IsZero
public import Guest.Data.NameStrings
public import Guest.Functions.Whir.IsZeroDef
public import Guest.Functions.Merkle.Meaning
public import Guest.Functions.Eq.MeaningP
import Guest.Functions.Common.Find

/-!
# `open_stacked`'s callees, placed on their regions

The form `CompleteRelRegD` and its lift `completeRelRegD_of_iff` are in `Lift/RegD.lean`.

**The leaves** (`OsCalleesRegD`, `osCalleesRegD_holds`): `verify_merkle_cap__L{D}`,
`fold_final_msg__L{n}` and `is_zero`, with their meanings (B1's `*_holds`) and the loads a kernel
check of each body bounds (`*Spec`). The Fiat-Shamir callees (`opening_message__L{n}_L{nonce}`,
`squeeze_point_from__L{n}`, `opening_tail_round`) return their own frame's state run, so they are
complete in the pointer form (`Functions/FiatShamir/SqueezePointC.lean`, `Functions/FiatShamir/TailRoundC.lean`). The grinds and
the fold rounds are inline in `open_stacked`'s body. `decode_query_windows`, which writes its own
frame run, has its own form (`QwDecodeAtDE`, `Functions/Bits/QueryWindowsAt.lean`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Lift (anyAtom)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The callees' loads -/

/-- `verify_merkle_cap__L{D}`'s: the cap's `2^(D+2)` cells (0), the `2^(D+1)` flags (1), the
cap leaves' among them. -/
def merkleCapSpec (D : ℕ) : List (ℕ × ℕ) := [(0, 2 ^ (D + 2)), (1, 2 ^ (D + 1))]

/-- `fold_final_msg__L{n}`'s: the `2^n` message words (0), the `n` coordinates (1). -/
def foldFinalSpec (n : ℕ) : List (ℕ × ℕ) := [(0, 2 ^ n), (1, n)]

/-- **`open_stacked`'s leaf callees, placed on their regions.** -/
structure OsCalleesRegD (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) : Prop where
  merkleCap : ∀ p ∈ merkleCapNames, CompleteRelRegD fs cert k p.1 (MeaningVerifyMerkleCap p.2)
    (RegPtrs (merkleCapSpec p.2))
  foldFinal : ∀ p ∈ foldFinalMsgNames, CompleteRelRegD fs cert k p.1 (MeaningFoldFinalMsg p.2)
    (RegPtrs (foldFinalSpec p.2))
  iz : CompleteRelRegD fs cert k fn_idx% «is_zero» (fun _ ↦ MeaningIsZero) (RegPtrs [])

/-! ### The kernel's checks -/

set_option maxRecDepth 100000 in
theorem merkleCap_leafSpec :
    (merkleCapNames.all fun p => leafSpecB p.1 (merkleCapSpec p.2)) = true := by
  decide +kernel

theorem iz_leafSpec : LeafSpecOk fn_idx% «is_zero» [] := by
  have hf : coreProgram.find? fn_idx% «is_zero» = some Fn.«is_zero».core := coreProgram_find?_at (j := idx% «is_zero») rfl
  exact ⟨_, hf, fun _ hq ↦ absurd hq List.not_mem_nil, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem foldFinal_leafSpec :
    (foldFinalMsgNames.all fun p => leafSpecB p.1 (foldFinalSpec p.2)) = true := by
  decide +kernel

/-- **`open_stacked`'s leaf callees are complete, placed on their regions**, at every frame size
and certificate, on memories defined below `2^k`. -/
theorem osCalleesRegD_holds (k : ℕ) : OsCalleesRegD fs cert k where
  merkleCap p hp := completeRelRegD_of_iff (leafSpecOk_all merkleCap_leafSpec p hp)
    (verify_merkle_cap_holds p hp) k
  foldFinal p hp := completeRelRegD_of_iff (leafSpecOk_all foldFinal_leafSpec p hp)
    (fold_final_msg_holds p hp) k
  iz := completeRelRegD_of_iff iz_leafSpec (fun rd a r ↦ is_zero_iff rd a r) k

end
end LeanVM.Guest.Functions
