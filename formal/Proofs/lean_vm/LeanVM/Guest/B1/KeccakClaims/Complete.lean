/-
  LeanVM.Guest.B1.KeccakClaims.Complete

  `keccak_claims`, completely: on a memory holding what the honest run writes, the function
  relates its arguments to a pointer to the sponge after its squeeze and the two sums.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.Sound
import Mathlib.Data.List.GetD
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`, completely

The function's permutation holds of the state the Spec's sponge reaches, so an honest memory gives
the rest (`keccak_claims_complete`): the capacity of the carried sponge `⟨S, []⟩` at `fs0`
(`PtrAt`), the words at `words`, the statement's weights at `weights` and a run of the state
after the squeeze at the returned pointer `p` (`StateAt`, the function's own frame run).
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

/-- **`keccak_claims` is complete**: on a memory holding the capacity of `S` at `fs0`, the output
and input words at `words`, the powers of the challenge squeezed from `⟨S, []⟩` at `weights` and a
run of the sponge's state after it at `p`, it relates its arguments to `p`, the input words' sum
and the output words' sum. -/
theorem keccak_claims_complete {rd : Reader} {fs0 words weights p : E} {S : KeccakState}
    {outs ins : List E} (ho : outs.length = keccakOutputWords) (hi : ins.length = keccakInputWords)
    (hfs : PtrAt rd fs0 S) (hwd : ReadsAt rd words (outs ++ ins)) (hwt : ReadsAt rd weights (kcCs S ++ kcEs S))
    (hp : StateAt rd p (kcRs S).2.state) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [fs0, words, weights]
      [p, dot (kcEs S) ins, dot (kcCs S) outs] := by
  have hl : (outs ++ ins).length = keccakOutputWords + keccakInputWords := by rw [List.length_append, ho, hi]
  -- the word places
  have hW : KcW rd words weights (kcRs S).1 (fun xs ↦ RetRun rd (⟨S, []⟩ : Fs).perm
      fun x ↦ [x, kcIn (kcRs S).1 xs, kcOut (kcRs S).1 xs] = [p, dot (kcEs S) ins, dot (kcCs S) outs])
      0 lit% nVirtualCols [] := by
    rw [show lit% nVirtualCols = (outs ++ ins).length by rw [hl]; rfl]
    refine kcW_complete _ 0 [] (by rwa [pow_zero, mul_one]) (fun j hj ↦ ?_) ?_
    · have hj' : j < keccakOutputWords + keccakInputWords := hl ▸ hj
      have hlen : j < (kcCs S ++ kcEs S).length := by
        rw [kcCs, kcEs, List.take_append_drop, kcPowers_length]; exact hj'
      have := hwt j hlen
      rw [← List.getD_eq_getElem _ 0 hlen, kcCs, kcEs, List.take_append_drop] at this
      rwa [Nat.zero_add, kcPw_getD _ hj']
    · rw [List.nil_append, kcIn_eq _ ho hi, kcOut_eq _ ho]
      exact retRun_iff.mpr ⟨p, hp, rfl⟩
  rw [kcRs, squeeze_fst] at hW
  rw [keccak_claims_cond, KcCond, permFrom_iff (pend := []) (by simp)]
  refine ⟨capOf S, hfs.capAt, ?_⟩
  beta_reduce
  rw [perm_congr_capOf (capOf_ofCap_capOf S)]
  exact hW

end
end LeanVM.Guest.B1.VerifySub
