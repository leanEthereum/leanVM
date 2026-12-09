module

public import Statement.LeanXmss

/-!
# Randomizer searches that exhaust the signing window

For a fixed forward function, any unsuccessful signing call identifies one public parameter and
starting randomizer for which every trial misses. The key and the inputs that derive them may
depend on the forward function.
-/

public section

open HashSig (HashOutput Message)
open LeanVM.Semantics (KeccakState)
open LeanXmss.KeyGenerationAndSigning LeanXmss.Verification

namespace LeanXmss.SigningFailure

private theorem bind_id {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

private theorem search_misses (check : Randomizer → Id (Option Encoding)) (base : Randomizer)
    {n t : Nat} (h : searchRandomizers check base n t = none) (j : Nat) (hj : j < n) :
    check (base + BitVec.ofNat 144 (t + j)) = none := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    rw [searchRandomizers] at h
    simp only [bind_id] at h
    split at h
    next => exact nomatch h
    next hm =>
      cases j with
      | zero => simpa using hm
      | succ j =>
        have step := ih h j (by omega)
        rwa [show t + 1 + j = t + (j + 1) by omega] at step

/-- A signing failure exhibits a public parameter and a starting randomizer whose entire window of
digests fails the signer's codeword test. -/
theorem exists_missed_window (π : KeccakState → KeccakState) (sk : SecretKey)
    (idx : LeafIndex) (msg : Message) (failed : sign (m := Id) π sk idx msg = none) :
    ∃ (p : PublicParameter) (base : Randomizer), ∀ j < randomizerAttemptLimit,
      ¬ Codeword.Valid (messageDigest (m := Id) π p idx msg (base + BitVec.ofNat 144 j)) := by
  let seed := schemeSeedOf (m := Id) π sk
  let p := publicParameterOf (m := Id) π seed
  let base := th (m := Id) π p (tweakFields 7 0 0 idx)
    (HashSig.littleEndianBytes 32 seed ++ msg.bytes.toList)
  let check := fun r ↦ Codeword.decode <$> messageDigest (m := Id) π p idx msg r
  change Option.map SignatureFields.toSignature (signWithSchemeSeed (m := Id) π seed p idx msg) =
    none at failed
  unfold signWithSchemeSeed at failed
  simp only [bind_id] at failed
  generalize ht : otsSign (m := Id) π p idx seed msg = signed at failed
  cases signed with
  | some pair => cases pair; exact nomatch failed
  | none =>
    change otsSignFrom (m := Id) π p idx seed msg base randomizerAttemptLimit 0 = none at ht
    unfold otsSignFrom at ht
    generalize hr : searchRandomizers (m := Id) check base randomizerAttemptLimit 0 = answer at ht
    cases answer with
    | some pair => cases pair; exact nomatch ht
    | none =>
      refine ⟨p, base, fun j hj valid ↦ ?_⟩
      have miss := search_misses check base hr j hj
      simp only [Nat.zero_add] at miss
      change Codeword.decode (messageDigest (m := Id) π p idx msg _) = none at miss
      simp [Codeword.decode, valid] at miss

end LeanXmss.SigningFailure
