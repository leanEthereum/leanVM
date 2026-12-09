module

public import Statement.LeanXmss
import LeanXmss.Codec
import Common.SequenceFin
import Mathlib.Data.Nat.Bitwise

/-!
# Correctness of an honest leanXMSS signature

A successful randomizer trial determines the same codeword for signing and verification. The
verifier completes each opened chain to its endpoint and folds the signed leaf with the siblings
from key generation's tree. All three algorithms use the same deterministic forward function and
derive the same scheme seed and public parameter from the secret key; the bytes of the public key
and of the signature read back as their fields.
-/

public section

open HashSig (HashInput HashOutput Message WinternitzDigit chainLength)
open HashSig.OverPermutation LeanVM.Semantics
open LeanXmss LeanXmss.Verification LeanXmss.KeyGenerationAndSigning

namespace LeanXmss.Correctness

open Common (bind_id pure_id sequence_id)

private theorem walk_join {n : Nat} (step : Fin n → Digest → Id Digest)
    (a b : Nat) (v : Digest) :
    walkChain step a b (walkChain step 0 a v) = walkChain step 0 (a + b) v := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [walkChain, bind_id, ih, Nat.zero_add]
    rfl

private theorem recover_opened (π : KeccakState → KeccakState) (p : PublicParameter)
    (key : LeafIndex) (i : ChainIndex) (digit : WinternitzDigit) (v : Digest) :
    recoverChain (m := Id) π p key i digit
        (chainWalk (m := Id) π p key i 0 digit.val v) =
      chainWalk (m := Id) π p key i 0 (chainLength - 1) v := by
  unfold recoverChain chainWalk
  rw [walk_join, Nat.add_sub_of_le (by have := digit.isLt; omega)]

/-- Folding a leaf with siblings from the same tree returns its ancestor at the given height. -/
theorem path_root {h k : Nat} (leaf : Nat → Id Digest)
    (node : Nat → Nat → HashInput → Id Digest) (path : Nat → Digest)
    (hp : ∀ l < h, path l = buildTreeWith LeanXmss.nodePayload leaf node l ((k / 2^l) ^^^ 1)) :
    foldPathWith LeanXmss.nodePayload node k path h (leaf k) = buildTreeWith LeanXmss.nodePayload leaf node h (k / 2^h) := by
  induction h with
  | zero => simp [foldPathWith, buildTreeWith, pure_id]
  | succ l ih =>
    simp only [foldPathWith, buildTreeWith, bind_id]
    rw [ih (fun j hj => hp j (by omega)), hp l (by omega), Nat.testBit_eq_decide_div_mod_eq,
      pow_succ, ← Nat.div_div_eq_div_mul]
    generalize k / 2 ^ l = z
    by_cases odd : z % 2 = 1
    · simp only [odd, decide_true, ite_true, Nat.xor_one_of_odd (Nat.odd_iff.mpr odd)]
      rw [show z - 1 = 2 * (z / 2) by omega, show 2 * (z / 2) + 1 = z by omega]
    · simp only [odd, decide_false, Bool.false_eq_true, ite_false,
        Nat.xor_one_of_even (n := z) (Nat.even_iff.mpr (by omega))]
      rw [show 2 * (z / 2) = z by omega]

private theorem tree_root (π : KeccakState → KeccakState) (p : PublicParameter) (seed : HashOutput)
    (key : LeafIndex) :
    treeFold (m := Id) π p key (treePath (m := Id) π p seed key) logLifetime
      (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key seed)) =
      treeNode (m := Id) π p seed logLifetime 0 := by
  let leaf (j : Nat) : Id Digest := do
    let i : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
    leafHash π p i (← oneTimePublicKey π p i seed)
  let node (l j : Nat) := tweakableHash (m := Id) π p (.node (l + 1) j)
  have hk : key.val / 2^logLifetime = 0 := Nat.div_eq_of_lt key.isLt
  have hl : leaf key.val = leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key seed) := by
    simp [leaf, Nat.mod_eq_of_lt key.isLt, bind_id]
  unfold treeFold
  rw [← hl]
  change _ = buildTreeWith LeanXmss.nodePayload leaf node logLifetime 0
  rw [← hk]
  apply path_root
  intro l h
  simp only [h, dite_true, treePath, sequence_id]
  rfl

/-- A successful randomizer search returns a pair accepted by its check function. -/
theorem search_sound (check : Randomizer → Id (Option Encoding)) (base r : Randomizer)
    (enc : Encoding) (n t : Nat)
    (hs : searchRandomizers check base n t = some (r, enc)) : check r = some enc := by
  induction n generalizing t with
  | zero => exact nomatch hs
  | succ n ih =>
    rw [searchRandomizers] at hs
    simp only [bind_id, pure_id] at hs
    split at hs
    next e he =>
      cases Option.some.inj hs
      exact he
    next => exact ih _ hs

private theorem scan_leaf (π : KeccakState → KeccakState) (p : PublicParameter) (key : LeafIndex)
    (seed : HashOutput) (msg : Message) (base : Randomizer) (n t : Nat)
    (r : Randomizer) (values : ChainIndex → Digest)
    (hs : otsSignFrom (m := Id) π p key seed msg base n t = some (r, values)) :
    otsLeaf (m := Id) π p key msg r values =
      some (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key seed)) := by
  let check := fun rho ↦ Codeword.decode <$> messageDigest (m := Id) π p key msg rho
  unfold otsSignFrom at hs
  generalize hsearch : searchRandomizers (m := Id) check base n t = answer at hs
  cases answer with
  | none => exact nomatch hs
  | some pair =>
    obtain ⟨rho, enc⟩ := pair
    have henc := search_sound check base rho enc n t hsearch
    change Codeword.decode (messageDigest (m := Id) π p key msg rho) = some enc at henc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    simp only [otsLeaf, bind_id, pure_id, henc, sequence_id, oneTimePublicKey, recover_opened]

/-- **Every signature the signer returns verifies** for its message under the public key of the
same secret key. -/
theorem verify_of_sign : LeanXmssCorrect := by
  intro π secretKey key msg sig hs
  let s := schemeSeedOf (m := Id) π secretKey
  let p := publicParameterOf (m := Id) π s
  change Option.map SignatureFields.toSignature (signWithSchemeSeed (m := Id) π s p key msg) =
    some sig at hs
  unfold signWithSchemeSeed at hs
  simp only [bind_id, pure_id] at hs
  generalize ht : otsSign (m := Id) π p key s msg = result at hs
  cases result with
  | none => exact nomatch hs
  | some pair =>
    obtain ⟨r, values⟩ := pair
    have heq := Option.some.inj hs
    subst sig
    have hl := scan_leaf π p key s msg _ randomizerAttemptLimit 0 r values
      (by simpa only [otsSign, bind_id] using ht)
    change verify (m := Id) π
      (PublicKeyFields.toPublicKey ⟨treeNode (m := Id) π p s logLifetime 0, p⟩) msg _ = true
    rw [Verification.verify_toPublicKey, SignatureFields.toSignature_fields]
    simp only [verifyFields, bind_id, pure_id, hl, tree_root, decide_true]

/-- info: 'LeanXmss.Correctness.verify_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_of_sign

end LeanXmss.Correctness

end
