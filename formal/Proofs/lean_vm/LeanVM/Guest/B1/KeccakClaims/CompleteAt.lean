/-
  LeanVM.Guest.B1.KeccakClaims.CompleteAt

  `keccak_claims` complete, placed, within its frame: it returns the two sums.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.Complete
public import LeanVM.Guest.Budget.LiftB
import LeanVM.Guest.B1.Opening.CapPlacedE
import LeanVM.Guest.B1.Common.Find
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`, placed

Its body is a straight leaf loading the words and the weights (`kc_leaf`, by the kernel). On a
memory holding both, its relation holds (`keccak_claims_complete`), so `completeRelRegDB_of_iff`
places it.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `keccak_claims` is a leaf loading `words[0 .. nVirtualCols)` and `weights[0 .. nVirtualCols)`. -/
theorem kc_leaf : LeafSpecOk fn_idx% «keccak_claims» [(1, lit% nVirtualCols), (2, lit% nVirtualCols)] :=
  leafSpecOk_of (by decide +kernel)

/-- **`keccak_claims` is complete, placed, within its frame**: on a memory holding the output and
input words at `g^wE` and the powers of `rWord` at `g^wtE` (`kcCs`, `kcEs`), it returns the input
and the output sums (`runsTo_keccakClaims`: the run of `keccakClaims outs ins` from a sponge whose
challenge is `rWord`). -/
theorem keccak_claims_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (rWord : E)
    {outs ins : List E} (ho : outs.length = keccakOutputWords) (hi : ins.length = keccakInputWords)
    (wE wtE : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «keccak_claims» [(wE, outs ++ ins), (wtE, kcCs rWord ++ kcEs rWord)]
      [rWord, ofK (addressOfIndex wE), ofK (addressOfIndex wtE)]
      (Returns [dot (kcEs rWord) ins, dot (kcCs rWord) outs]) (fun _ => True)
      (fs fn_idx% «keccak_claims») := by
  have hwl : (kcCs rWord ++ kcEs rWord).length = lit% nVirtualCols := by
    rw [kcCs, kcEs, List.take_append_drop, kcPowers_length]; rfl
  have hol : outs.length = lit% keccakOutputWords := ho
  have hil : ins.length = lit% keccakInputWords := hi
  refine completeRelRegDB_of_iff (Pre := fun rd ↦ coreProgram.Rel rd fn_idx% «keccak_claims») kc_leaf
    (fun _ _ _ => Iff.rfl) κ (B := fun _ => fs fn_idx% «keccak_claims»)
    (fun rd t a r hn hv hb => (total_leaf_eq kc_leaf rd t a r hn hv hb).le) _ _ _
    (fun q hq t ht => ?_) fun rd _ hm => keccak_claims_complete ho hi
      (hm (wE, outs ++ ins) (by simp)) (hm (wtE, kcCs rWord ++ kcEs rWord) (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨wE + t, Main.addr_ofK _ _, ⟨_, .head _, by simp, by simp [hol, hil]; omega⟩⟩
  · exact ⟨wtE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.head _), by simp, by rw [hwl]; omega⟩⟩

end
end LeanVM.Guest.B1.VerifySub
