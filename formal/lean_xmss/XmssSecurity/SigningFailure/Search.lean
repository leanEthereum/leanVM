module

public import Statement.LeanXmss

/-!
# Randomizer searches that exhaust the signing window

For a fixed forward function, any unsuccessful signing call identifies a public parameter, root and
starting randomizer for which every trial misses. The key and the inputs that derive them may
depend on the forward function.
-/

public section

open HashSig (HashOutput Message)
open LeanVM.Semantics (KeccakState)
open LeanXmss.KeyGenerationAndSigning LeanXmss.Verification

namespace LeanXmss.SigningFailure

private theorem bind_id {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

open HashSig HashSig.OverPermutation

attribute [local irreducible] randomizerTrial messageDigest otsSecrets chainWalk Codeword.decode

private theorem scan_misses (π : KeccakState → KeccakState) (p root : Digest) (idx : LeafIndex)
    (sk : SecretKey) (msg : Message) (base : Randomizer) {n t : Nat}
    (h : otsSignFrom (m := Id) π p root idx sk msg base n t = none) (j : Nat) (hj : j < n) :
    ¬Codeword.Valid (messageDigest (m := Id) π p root idx msg (randomizerTrial base (t+j))) := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    let rho := randomizerTrial base t
    let xs := otsSecrets (m := Id) π p idx sk
    let opens (e : Encoding) := fun i ↦ chainWalk (m := Id) π p idx i 0 (e i).val (xs i)
    change (match Codeword.decode (messageDigest (m := Id) π p root idx msg rho) with
      | some e => some (rho, sequenceFin (m := Id) (opens e))
      | none => otsSignFrom (m := Id) π p root idx sk msg base n (t+1)) =
      (none : Option (Randomizer × (ChainIndex → Digest))) at h
    cases hd : Codeword.decode (messageDigest (m := Id) π p root idx msg rho) with
    | some e =>
      rw [hd] at h
      exact False.elim (Option.some_ne_none _ h)
    | none =>
      rw [hd] at h
      cases j with
      | zero =>
        intro hv
        simp only [Nat.add_zero] at hv
        change Codeword.Valid (messageDigest (m := Id) π p root idx msg rho) at hv
        rw [Codeword.decode, ite_eq_left hv] at hd
        exact Option.some_ne_none _ hd
      | succ j =>
        have step := ih h j (by omega)
        rwa [show t + 1 + j = t + (j+1) by omega] at step

/-- Every failed signature gives an exhausted digest window at its parameter, root and leaf. -/
theorem exists_missed_window (π : KeccakState → KeccakState) (sk : SecretKey)
    (i : LeafIndex) (m : Message) (failed : sign (m := Id) π sk i m = none) :
    ∃ (p root base : Digest), ∀ j < randomizerAttemptLimit,
      ¬Codeword.Valid (messageDigest (m := Id) π p root i m (randomizerTrial base j)) := by
  let keys := deriveKeys (m := Id) π sk
  let root := treeNode (m := Id) π keys.1 sk logLifetime 0
  let base := randomizerBaseOf (m := Id) π keys.2 keys.1 m i
  change Option.map SignatureFields.toSignature (signWithKeys (m := Id) π sk keys.1 keys.2 root i m) = none at failed
  unfold signWithKeys at failed
  simp only [bind_id] at failed
  generalize ht : otsSign (m := Id) π keys.1 keys.2 root i sk m = result at failed
  cases result with
  | some pair => cases pair; exact nomatch failed
  | none =>
    change otsSignFrom (m := Id) π keys.1 root i sk m base randomizerAttemptLimit 0 = none at ht
    exact ⟨keys.1, root, base, fun j hj ↦ by simpa using scan_misses π keys.1 root i sk m base ht j hj⟩

end LeanXmss.SigningFailure
