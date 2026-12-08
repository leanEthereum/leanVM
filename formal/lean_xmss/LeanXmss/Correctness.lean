module

public import LeanXmss.Codec
import Mathlib.Data.Nat.Bitwise

/-!
# leanXMSS correctness

The verifier accepts every signature the signer returns, under the public key of the same secret
key, when the permutation is a function (`Id`): over Keccak-f[1600], `verifyWithKeccak` accepts
(`verifyWithKeccak_keygen_sign`). Signing returns nothing only when no randomizer of the `2^32`
trials gives a codeword, so the one hypothesis is that it returned a signature.
-/

@[expose] public section

namespace LeanXmss.Correctness

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open LeanVM.Semantics (KeccakState)

/-! ## The shared combinators, run as functions -/

/-- Over `Id`, `sequenceFin` is its computations' results. -/
theorem sequenceFin_id {α : Type} {n : Nat} (c : Fin n → Id α) :
    Id.run (sequenceFin c) = fun i ↦ Id.run (c i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    simp only [sequenceFin, Id.run_bind, Id.run_pure, ih]
    split
    · next h => exact congrArg (fun j ↦ Id.run (c j)) (Fin.ext h.symm)
    · next h => exact congrArg (fun j ↦ Id.run (c j)) (Fin.ext (by simp; omega))

/-- A walk of `a + b` steps is `a` steps, then `b` more from where they end. -/
theorem walkChain_add {S : Nat} (step : Fin S → Digest → Id Digest) (start a : Nat)
    (value : Digest) (b : Nat) :
    Id.run (walkChain step start (a + b) value) =
      Id.run (walkChain step (start + a) b (Id.run (walkChain step start a value))) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, walkChain, walkChain, Id.run_bind, Id.run_bind, ih, Nat.add_assoc]

/-- Folding the node `n 0 index` with its siblings in `n` climbs `n`, for any node function whose
nodes above `index` are the hashes of their children: after `l` levels, the node above `index` at
level `l`. -/
theorem foldPath_nodes {node : Nat → Nat → HashInput → Id Digest} (n : Nat → Nat → Digest)
    (index : Nat) (sibling : Nat → Digest) (levels : Nat)
    (hnode : ∀ l < levels, n (l + 1) (index / 2 ^ (l + 1)) =
      Id.run (node l (index / 2 ^ (l + 1)) (nodePayload (n l (2 * (index / 2 ^ (l + 1))))
        (n l (2 * (index / 2 ^ (l + 1)) + 1)))))
    (hsibling : ∀ l < levels, sibling l = n l (index / 2 ^ l ^^^ 1)) :
    ∀ l ≤ levels, Id.run (foldPath node index sibling l (n 0 index)) = n l (index / 2 ^ l) := by
  intro l
  induction l with
  | zero => intro _; simp [foldPath]
  | succ l ih =>
    intro hl
    have hq : index / 2 ^ (l + 1) = index / 2 ^ l / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hbit : (index / 2 ^ l).testBit 0 = index.testBit l := by
      simpa only [Nat.zero_add] using (Nat.testBit_add index 0 l).symm
    rw [foldPath, Id.run_bind, ih (by omega), hsibling l (by omega), hnode l (by omega), hq, ← hbit]
    generalize index / 2 ^ l = q
    -- The node at level `l` is the left child exactly when `q` is even.
    rcases Nat.even_or_odd q with heven | hodd
    · have hbit0 : q.testBit 0 = false :=
        Nat.mod_two_eq_zero_iff_testBit_zero.mp (Nat.even_iff.mp heven)
      have hleft : 2 * (q / 2) = q := by have := Nat.even_iff.mp heven; omega
      rw [Nat.xor_one_of_even heven, hbit0, hleft]
      rfl
    · have hbit1 : q.testBit 0 = true :=
        Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp hodd)
      have hleft : 2 * (q / 2) = q - 1 := by have := Nat.odd_iff.mp hodd; omega
      have hright : q - 1 + 1 = q := by have := Nat.odd_iff.mp hodd; omega
      rw [Nat.xor_one_of_odd hodd, hbit1, hleft, hright]
      rfl

/-! ## The one-time signature -/

variable (π : KeccakState → Id KeccakState)

/-- A randomizer signing returns makes the message digest a codeword, and the chain values are
the chains walked from their starts to that codeword's digits. -/
private theorem otsSignFrom_eq_some {parameter : PublicParameter} {key : LeafIndex} {seed : HashOutput}
    {message : Message} {randomizerBase randomizer : Randomizer}
    {values : ChainIndex → Digest} :
    ∀ {attempts trial : Nat},
      Id.run (otsSignFrom π parameter key seed message randomizerBase attempts trial) =
        some (randomizer, values) →
      ∃ encoding, Codeword.decode (Id.run (messageDigest π parameter key message randomizer)) =
          some encoding ∧
        values = fun chainIndex ↦ Id.run (chainWalk π parameter key chainIndex 0
          (encoding chainIndex).val (Id.run (otsSecrets π parameter key seed) chainIndex))
  | 0, _, h => by simp [otsSignFrom] at h
  | attempts + 1, trial, h => by
    rw [otsSignFrom, Id.run_bind] at h
    split at h
    · next encoding hdecode =>
      simp only [Id.run_bind, Id.run_pure, sequenceFin_id, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨encoding, hdecode, rfl⟩
    · exact otsSignFrom_eq_some h

/-- The leaf an honest one-time signature recovers is the leaf of the key's public key. -/
private theorem otsLeaf_of_otsSign {parameter : PublicParameter} {key : LeafIndex} {seed : HashOutput}
    {message : Message} {randomizer : Randomizer} {values : ChainIndex → Digest}
    (h : Id.run (otsSign π parameter key seed message) = some (randomizer, values)) :
    Id.run (otsLeaf π parameter key message randomizer values) =
      some (Id.run (leafHash π parameter key (Id.run (oneTimePublicKey π parameter key seed)))) := by
  rw [otsSign, Id.run_bind] at h
  obtain ⟨encoding, hdecode, rfl⟩ := otsSignFrom_eq_some π h
  have hchain (chainIndex : ChainIndex) :
      Id.run (recoverChain π parameter key chainIndex (encoding chainIndex)
          (Id.run (chainWalk π parameter key chainIndex 0 (encoding chainIndex).val
            (Id.run (otsSecrets π parameter key seed) chainIndex)))) =
        Id.run (chainWalk π parameter key chainIndex 0 (chainLength - 1)
          (Id.run (otsSecrets π parameter key seed) chainIndex)) := by
    have hdigit := (encoding chainIndex).isLt
    have hwalk := walkChain_add (fun step value ↦ tweakableHash π parameter (.chain key step)
      (chainPayload chainIndex value)) 0 (encoding chainIndex).val
      (Id.run (otsSecrets π parameter key seed) chainIndex) (chainLength - 1 - (encoding chainIndex).val)
    rw [Nat.zero_add, Nat.add_sub_cancel' (by omega)] at hwalk
    exact hwalk.symm
  simp only [otsLeaf, oneTimePublicKey, Id.run_bind, Id.run_pure, hdecode, sequenceFin_id, hchain]

/-! ## The tree -/

/-- An honest one-time signature of key `leafIndex` recovers the tree's leaf `leafIndex`. -/
theorem otsLeaf_eq_treeNode {parameter : PublicParameter} {seed : HashOutput}
    {leafIndex : LeafIndex} {message : Message} {randomizer : Randomizer}
    {values : ChainIndex → Digest}
    (hots : Id.run (otsSign π parameter leafIndex seed message) = some (randomizer, values)) :
    Id.run (otsLeaf π parameter leafIndex message randomizer values) =
      some (Id.run (treeNode π parameter seed 0 leafIndex.val)) := by
  have hkey (h : leafIndex.val % lifetime < lifetime) :
      (⟨leafIndex.val % lifetime, h⟩ : LeafIndex) = leafIndex :=
    Fin.ext (Nat.mod_eq_of_lt leafIndex.isLt)
  rw [otsLeaf_of_otsSign π hots, treeNode, buildTree, Id.run_bind]
  simp only [hkey]

/-- The tree's leaf `leafIndex` and the signer's path fold into the tree's root. -/
private theorem treeFold_treePath (parameter : PublicParameter) (seed : HashOutput)
    (leafIndex : LeafIndex) :
    Id.run (treeFold π parameter leafIndex (Id.run (treePath π parameter seed leafIndex))
        logLifetime (Id.run (treeNode π parameter seed 0 leafIndex.val))) =
      Id.run (treeNode π parameter seed logLifetime 0) := by
  unfold treeFold
  conv => rhs; rw [← Nat.div_eq_of_lt (show leafIndex.val < 2 ^ logLifetime from leafIndex.isLt)]
  unfold treeNode
  refine foldPath_nodes (fun l j ↦ Id.run (buildTree _ _ l j)) _ _ logLifetime (fun _ _ ↦ rfl)
    (fun l hl ↦ ?_) logLifetime le_rfl
  rw [dite_eq_left_of_eq_true (eq_true hl), treePath, sequenceFin_id]
  rfl

/-! ## Signing and verification -/

/-- Signing derives the scheme seed and the public parameter as key generation does. -/
private theorem sign_run (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    Id.run (sign π secretKey leafIndex message) =
      Option.map SignatureFields.toSignature (Id.run (signWithSchemeSeed π
        (Id.run (schemeSeedOf π secretKey))
        (Id.run (publicParameterOf π (Id.run (schemeSeedOf π secretKey)))) leafIndex message)) :=
  rfl

/-- Signing with the scheme seed: the one-time signature, if the codeword search finds one, and
the key's path. -/
private theorem signWithSchemeSeed_run (seed : HashOutput) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (message : Message) :
    Id.run (signWithSchemeSeed π seed parameter leafIndex message) =
      (Id.run (otsSign π parameter leafIndex seed message)).map fun signed ↦
        ⟨leafIndex, signed.1, signed.2, Id.run (treePath π parameter seed leafIndex)⟩ := by
  rw [signWithSchemeSeed]
  -- Keep the codeword search opaque: the kernel must never unfold its `2^32` trials.
  generalize otsSign π parameter leafIndex seed message = result
  rcases (result : Option (Randomizer × (ChainIndex → Digest))) with _ | ⟨randomizer, values⟩ <;>
    rfl

/-- A signature that signing returns: an honest one-time signature of key `leafIndex` and the
key's path, under the scheme seed and the public parameter key generation derives. -/
private theorem sign_eq_some {secretKey : SecretKey} {leafIndex : LeafIndex} {message : Message}
    {signature : Signature}
    (hsign : Id.run (sign π secretKey leafIndex message) = some signature) :
    ∃ randomizer values,
      Id.run (otsSign π (Id.run (publicParameterOf π (Id.run (schemeSeedOf π secretKey))))
        leafIndex (Id.run (schemeSeedOf π secretKey)) message) = some (randomizer, values) ∧
      signature = SignatureFields.toSignature ⟨leafIndex, randomizer, values,
        Id.run (treePath π (Id.run (publicParameterOf π (Id.run (schemeSeedOf π secretKey))))
          (Id.run (schemeSeedOf π secretKey)) leafIndex)⟩ := by
  rw [sign_run, signWithSchemeSeed_run] at hsign
  generalize Id.run (otsSign π _ leafIndex _ message) = result at hsign ⊢
  rcases result with _ | ⟨randomizer, values⟩
  · simp at hsign
  · simp only [Option.map_some, Option.some.injEq] at hsign
    exact ⟨randomizer, values, rfl, hsign.symm⟩

/-- Key generation's fields: the tree's root and the public parameter. -/
private theorem keygenFields_run (secretKey : SecretKey) :
    Id.run (keygenFields π secretKey) =
      ⟨Id.run (treeNode π (Id.run (publicParameterOf π (Id.run (schemeSeedOf π secretKey))))
        (Id.run (schemeSeedOf π secretKey)) logLifetime 0),
       Id.run (publicParameterOf π (Id.run (schemeSeedOf π secretKey)))⟩ := by
  rw [keygenFields, Id.run_bind, Id.run_bind, Id.run_bind, Id.run_pure]

/-- The verifier accepts when the one-time signature recovers a leaf and the path folds it into
the public key's root. -/
theorem verifyFields_of_root {publicKey : PublicKeyFields} {message : Message}
    {signature : SignatureFields} {leaf : Digest}
    (hleaf : Id.run (otsLeaf π publicKey.parameter signature.leafIndex message
      signature.randomizer signature.chainValues) = some leaf)
    (hroot : Id.run (treeFold π publicKey.parameter signature.leafIndex
      signature.authenticationPath logLifetime leaf) = publicKey.root) :
    Id.run (verifyFields π publicKey message signature) = true := by
  rw [verifyFields]
  generalize otsLeaf π publicKey.parameter signature.leafIndex message signature.randomizer
    signature.chainValues = recovered at hleaf
  subst hleaf
  exact decide_eq_true hroot

/-- **leanXMSS correctness**, over any permutation run as a function: the public key of a secret
key verifies every signature that signing with it returns. -/
theorem verify_keygen_sign (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature)
    (hsign : Id.run (sign π secretKey leafIndex message) = some signature) :
    Id.run (verify π (Id.run (keygen π secretKey)) message signature) = true := by
  obtain ⟨randomizer, values, hots, rfl⟩ := sign_eq_some π hsign
  rw [keygen, Id.run_map, keygenFields_run, verify, PublicKeyFields.toPublicKey_fields,
    SignatureFields.toSignature_fields]
  exact verifyFields_of_root π (otsLeaf_eq_treeNode π hots) (treeFold_treePath π _ _ _)

/-- **leanXMSS correctness as deployed**: over Keccak-f[1600], the public key of a secret key
verifies every signature that signing with it returns. -/
theorem verifyWithKeccak_keygen_sign (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature)
    (hsign : Id.run (sign (m := Id) LeanVM.Semantics.keccakF1600 secretKey leafIndex message) =
      some signature) :
    verifyWithKeccak (Id.run (keygen (m := Id) LeanVM.Semantics.keccakF1600 secretKey)) message
      signature = true :=
  verify_keygen_sign _ secretKey leafIndex message signature hsign

end LeanXmss.Correctness

end
