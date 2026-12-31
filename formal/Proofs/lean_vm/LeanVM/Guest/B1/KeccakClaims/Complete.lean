/-
  LeanVM.Guest.B1.KeccakClaims.Complete

  `keccak_claims`, completely: on a memory holding what the honest run writes, the function
  relates its arguments to the two sums.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.Sound
import Mathlib.Data.List.GetD
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`, completely

On a memory holding the words at `words` and the statement's weights at `weights`, `keccak_claims`
relates its arguments to the two sums (`keccak_claims_complete`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The word places from `p`** hold of the words at `words·g^p` and the weights `kcPw rWord` at
`weights`. -/
theorem kcW_complete {rd : Reader} {words weights rWord : E} {k : List E → Prop} :
    ∀ (xs : List E) (p : ℕ) (acc : List E), ReadsAt rd (words * gen ^ p) xs →
      (∀ j < xs.length, LoadHolds rd weights (p + j) (kcPw rWord (p + j))) → k (acc ++ xs) →
      KcW rd words weights rWord k p xs.length acc
  | [], _, acc, _, _, hk => by rw [List.append_nil] at hk; exact hk
  | x :: xs, p, acc, hr, hw, hk => by
    obtain ⟨hx, hr⟩ := readsAt_cons_pow.mp hr
    refine ⟨by simpa using hw 0 (by simp), x, hx, kcW_complete xs (p + 1) _ hr (fun j hj ↦ ?_)
      (by simpa using hk)⟩
    rw [show p + 1 + j = p + (j + 1) by omega]
    exact hw (j + 1) (by simpa using hj)

/-- **`keccak_claims` is complete**: on a memory holding the output and input words at `words` and
the powers of `rWord` at `weights`, it relates its arguments to the input words' sum and the output
words' sum. -/
theorem keccak_claims_complete {rd : Reader} {rWord words weights : E}
    {outs ins : List E} (ho : outs.length = keccakOutputWords) (hi : ins.length = keccakInputWords)
    (hwd : ReadsAt rd words (outs ++ ins)) (hwt : ReadsAt rd weights (kcCs rWord ++ kcEs rWord)) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [rWord, words, weights]
      [dot (kcEs rWord) ins, dot (kcCs rWord) outs] := by
  have hl : (outs ++ ins).length = keccakOutputWords + keccakInputWords := by rw [List.length_append, ho, hi]
  -- the word places
  have hW : KcW rd words weights rWord (fun xs ↦
      [kcIn rWord xs, kcOut rWord xs] = [dot (kcEs rWord) ins, dot (kcCs rWord) outs]) 0 lit% nVirtualCols [] := by
    rw [show lit% nVirtualCols = (outs ++ ins).length by rw [hl]; rfl]
    refine kcW_complete _ 0 [] (by rwa [pow_zero, mul_one]) (fun j hj ↦ ?_) ?_
    · have hj' : j < keccakOutputWords + keccakInputWords := hl ▸ hj
      have hlen : j < (kcCs rWord ++ kcEs rWord).length := by
        rw [kcCs, kcEs, List.take_append_drop, kcPowers_length]; exact hj'
      have := hwt j hlen
      rw [← List.getD_eq_getElem _ 0 hlen, kcCs, kcEs, List.take_append_drop] at this
      rwa [Nat.zero_add, kcPw_getD _ hj']
    · rw [List.nil_append, kcIn_eq _ ho hi, kcOut_eq _ ho]
      rfl
  rw [keccak_claims_cond, KcCond]
  exact hW

end
end LeanVM.Guest.B1.VerifySub
