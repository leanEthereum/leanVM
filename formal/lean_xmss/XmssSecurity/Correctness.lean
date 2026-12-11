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
use the same derived public parameter and tree root; the bytes of the public key
and of the signature read back as their fields.
-/

public section

open HashSig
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

/-- Folding a leaf with siblings from the same tree returns its ancestor at the given height. -/
theorem path_root {h k : Nat} (leaf : Nat → Id Digest)
    (node : Nat → Nat → HashInput → Id Digest) (path : Nat → Digest)
    (hp : ∀ l < h, path l = buildTree leaf node l ((k / 2^l) ^^^ 1)) :
    foldPath node k path h (leaf k) = buildTree leaf node h (k / 2^h) := by
  exact foldPath_nodes (buildTree leaf node) k path h (fun _ _ ↦ rfl) hp h le_rfl

private theorem tree_root (π : KeccakState → KeccakState) (p : PublicParameter) (seed : SecretKey)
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
  change _ = buildTree leaf node logLifetime 0
  rw [← hk]
  apply path_root
  intro l h
  simp only [h, dite_true, treePath, sequence_id]
  rfl

attribute [local irreducible] randomizerTrial messageDigest Codeword.decode otsSecrets chainWalk leafHash treeNode

private theorem scan_leaf (π : KeccakState → KeccakState) (p : PublicParameter) (root : Digest)
    (key : LeafIndex) (sk : SecretKey) (msg : Message) (base : Randomizer) (n t : Nat)
    (r : Randomizer) (values : ChainIndex → Digest)
    (hs : otsSignFrom (m := Id) π p root key sk msg base n t = some (r, values)) :
    otsLeaf (m := Id) π p root key msg r values =
      some (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key sk)) := by
  induction n generalizing t with
  | zero => exact nomatch hs
  | succ n ih =>
    let rho := randomizerTrial base t
    let xs := otsSecrets (m := Id) π p key sk
    let opens (e : Encoding) := fun i ↦ chainWalk (m := Id) π p key i 0 (e i).val (xs i)
    change (match Codeword.decode (messageDigest (m := Id) π p root key msg rho) with
      | some e => some (rho, sequenceFin (m := Id) (opens e))
      | none => otsSignFrom (m := Id) π p root key sk msg base n (t+1)) = some (r, values) at hs
    cases he : Codeword.decode (messageDigest (m := Id) π p root key msg rho) with
    | none =>
      rw [he] at hs
      exact ih _ hs
    | some enc =>
      rw [he] at hs
      have pair := Option.some.inj hs
      have hr := congrArg Prod.fst pair
      have hx := congrArg Prod.snd pair
      change rho = r at hr
      change sequenceFin (m := Id) (opens enc) = values at hx
      rw [← hr, ← hx, sequence_id]
      simp only [otsLeaf, bind_id, pure_id, he, sequence_id, opens, oneTimePublicKey, recover_opened]
      rfl

/-- A successful one-time signature reconstructs the honest leaf under the same root and key. -/
theorem otsLeaf_of_otsSign (π : KeccakState → KeccakState) (p : PublicParameter) (prf : List UInt8)
    (root : Digest) (key : LeafIndex) (sk : SecretKey) (msg : Message) (r : Randomizer)
    (values : ChainIndex → Digest) (hs : otsSign (m := Id) π p prf root key sk msg = some (r, values)) :
    otsLeaf (m := Id) π p root key msg r values =
      some (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key sk)) :=
  scan_leaf π p root key sk msg _ randomizerAttemptLimit 0 r values
    (by simpa only [otsSign, bind_id] using hs)

/-- An honest WOTS opening verifies with any authentication path that reconstructs
the advertised root. -/
theorem verify_of_ots_path (π : KeccakState → KeccakState) (p root : Digest) (prf : List UInt8)
    (sk : SecretKey) (key : LeafIndex) (msg : Message) (r : Randomizer)
    (values : ChainIndex → Digest) (path : Fin logLifetime → Digest)
    (signed : otsSign (m := Id) π p prf root key sk msg = some (r, values))
    (fold : treeFold (m := Id) π p key path logLifetime
      (leafHash (m := Id) π p key (oneTimePublicKey (m := Id) π p key sk)) = root) :
    verify (m := Id) π (PublicKeyFields.toPublicKey ⟨root, p⟩) msg
      (SignatureFields.toSignature ⟨key, r, values, path⟩) = true := by
  rw [Verification.verify_toPublicKey, SignatureFields.toSignature_fields]
  simp only [verifyFields, bind_id, pure_id, otsLeaf_of_otsSign π p prf root key sk msg r values signed, fold]
  exact decide_eq_true trivial

/-- **Every signature the signer returns verifies** for its message under the public key of the
same secret key. -/
theorem verify_of_sign : LeanXmssCorrect := by
  intro π secretKey key msg sig hs
  let keys := deriveKeys (m := Id) π secretKey
  let p := keys.1
  let root := treeNode (m := Id) π p secretKey logLifetime 0
  change Option.map SignatureFields.toSignature
    (signWithKeys (m := Id) π secretKey p keys.2 root key msg) = some sig at hs
  unfold signWithKeys at hs
  simp only [bind_id, pure_id] at hs
  generalize ht : otsSign (m := Id) π p keys.2 root key secretKey msg = result at hs
  cases result with
  | none => exact nomatch hs
  | some pair =>
    obtain ⟨r, values⟩ := pair
    have heq := Option.some.inj hs
    subst sig
    change verify (m := Id) π (PublicKeyFields.toPublicKey ⟨root, p⟩) msg _ = true
    exact verify_of_ots_path π p root keys.2 secretKey key msg r values _ ht (tree_root ..)

/-- info: 'LeanXmss.Correctness.verify_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_of_sign

end LeanXmss.Correctness

end
