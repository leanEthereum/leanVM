/-
  Guest.Functions.Whir.RoundComplete

  A fold round's honest sponge values, for the inline round's completeness.
-/

module

public import Guest.Functions.Whir.Round

/-!
# A fold round, honestly

The honest values of a fold round on the sponge's state and the five words at the cursor, value
by value (the sponge's three permutations `rdS1`, `rdS3`, `rdS4`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

/-! ## The honest values -/

/-- The four scalars' permutation, from the state `S`. -/
def rdS1 (S : KeccakState) (xs : List E) : KeccakState :=
  (⟨S, [(xs.getD 0 0, dsObserve), (xs.getD 1 0, dsObserve), (xs.getD 2 0, dsObserve),
    (xs.getD 3 0, dsObserve)]⟩ : Fs).perm

/-- The nonce's permutation. -/
def rdS3 (S : KeccakState) (xs : List E) : KeccakState :=
  (⟨rdS1 S xs, [(xs.getD 4 0, dsPowNonce)]⟩ : Fs).perm

/-- `β`'s permutation. -/
def rdS4 (S : KeccakState) (xs : List E) : KeccakState := (⟨rdS3 S xs, []⟩ : Fs).perm

/-! ## The meaning's sponges -/

/-- The meaning's sponges are the honest permutations. -/
theorem rd_sponges (S : KeccakState) (u0 w c0 c1 n2 : E) :
    let xs := [u0, w, c0, c1, n2]
    let m := [u0, w, c0, c1]
    (rdS2 S m).nonceState n2 = rdS3 S xs ∧
      rdG2 S m n2 = (challengeOf (rdS3 S xs), ⟨rdS3 S xs, []⟩) ∧
      (rdG2 S m n2).2.squeeze = (challengeOf (rdS4 S xs), ⟨rdS4 S xs, []⟩) := by
  intro xs m
  have hb : Pcs.Parameters.Whir.foldGrindingBits ≠ 0 := by decide
  have es : rdS2 S m = ⟨S, [(u0, dsObserve), (w, dsObserve), (c0, dsObserve), (c1, dsObserve)]⟩ := by
    rw [rdS2, absorbAll_four]
  have en : (rdS2 S m).nonceState n2 = rdS3 S xs := by
    rw [es]; simp [Fs.nonceState, Fs.absorb, rateScalars, rdS3, rdS1, xs]
  have e2 : rdG2 S m n2 = (challengeOf (rdS3 S xs), ⟨rdS3 S xs, []⟩) := by
    rw [rdG2, Fs.grindSqueeze_pos _ hb, en]
  refine ⟨en, e2, ?_⟩
  rw [e2]; rfl

end
end LeanVM.Guest.Functions.Whir
