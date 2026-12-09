module

public import XmssSecurity.Proof.MasterSeedCost
public import XmssSecurity.Proof.DerivationTable
import LeanXmss.Naturality
import Common.SequenceFin
import Common.SchemeNaturality
import XmssSecurity.Proof.HonestWork

/-!
# The forgery game with explicit derived values

The key generator and signer look up the parameter, chain starts and randomizer bases in one
table. Ordinary hash calls and the adversary's forward and inverse queries share a permutation.
-/

public section
namespace LeanXmss.DerivationTable
open Rpm HashSig HashSig.OverPermutation LeanVM.Semantics
open Verification KeyGenerationAndSigning PermutationCompletion MasterSeed

/-- Merkle subtree whose WOTS chain starts come from the supplied table. -/
@[expose] def tree {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (v : Values) :
    Nat → Nat → m LeanXmss.Digest :=
  buildTreeWith LeanXmss.nodePayload
    (fun j ↦ do
      let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
      let ends ← sequenceFin fun i ↦ chainWalk π v.parameter k i 0 (chainLength-1) (v.chain k i)
      leafHash π v.parameter k ends)
    (fun l j ↦ tweakableHash π v.parameter (.node (l+1) j))

/-- Public key obtained by hashing the full supplied tree. -/
@[expose] def publicKey {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (v : Values) :
    m PublicKey := do
  let root ← tree π v logLifetime 0
  pure (PublicKeyFields.toPublicKey ⟨root, v.parameter⟩)

/-- Byte signature using the supplied chain starts and message-specific randomizer base. -/
@[expose] def signature {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (v : Values)
    (r : SigningRequest) : m (Option Signature) := do
  let k := r.leafIndex
  let some (rho, digits) ← searchRandomizers (fun x ↦
    Codeword.decode <$> messageDigest π v.parameter k r.message x)
    (v.randomizer k r.message) randomizerAttemptLimit 0 | return none
  let chains ← sequenceFin fun i ↦
    chainWalk π v.parameter k i 0 (digits i).val (v.chain k i)
  let path ← sequenceFin fun i : Fin logLifetime ↦ tree π v i.val ((k.val / 2^i.val) ^^^ 1)
  return some (SignatureFields.toSignature ⟨k, rho, chains, path⟩)

/-- All signing requests use the same supplied table. The public permutation also interprets
the adversary and verifier in the original transcript game. -/
def game (v : Values) (π : Perm) (a : MasterSeed.Adversary) : Coins Bool :=
  (play (pure (publicKey (m := Id) π v)) (fun r ↦ pure (signature (m := Id) π v r)) a).interp (withPermutation π)

open Common (sequence_id bind_id pure_id)
private theorem map_id {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem tree_spec (π : Perm) (s : HashOutput) (h i : Nat) :
    treeNode (m := Id) π (values π s).parameter s h i = tree (m := Id) π (values π s) h i := by
  simp only [treeNode, tree, oneTimePublicKey, otsSecrets, bind_id, sequence_id, chain_spec]

attribute [local irreducible] tree treeNode searchRandomizers

private theorem sign_spec (π : Perm) (s : HashOutput) (r : SigningRequest) :
    Option.map SignatureFields.toSignature (signWithSchemeSeed (m := Id) π s (values π s).parameter
      r.leafIndex r.message) = signature (m := Id) π (values π s) r := by
  simp only [signWithSchemeSeed, otsSign, otsSignFrom, bind_id, randomizer_spec, signature,
    otsSecrets, treePath, sequence_id, chain_spec, tree_spec, map_id]
  cases searchRandomizers (m := Id) (fun rho ↦ Codeword.decode <$>
      messageDigest (m := Id) π (values π s).parameter r.leafIndex r.message rho)
    ((values π s).randomizer r.leafIndex r.message) randomizerAttemptLimit 0 <;> rfl

private def keysM {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (s : HashOutput) :
    m PublicKey := do
  let p ← publicParameterOf π s
  let root ← treeNode π p s logLifetime 0
  pure (PublicKeyFields.toPublicKey ⟨root,p⟩)

private def sigM {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (s : HashOutput)
    (r : SigningRequest) : m (Option Signature) := do
  let p ← publicParameterOf π s
  Option.map SignatureFields.toSignature <$> signWithSchemeSeed π s p r.leafIndex r.message

section
variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    (φ : ∀ {α}, m α → n α) (ret : ∀ {α} (x : α), φ (pure x) = pure x)
    (seq : ∀ {α β} (x : m α) (k : α → m β), φ (x >>= k) = φ x >>= fun a ↦ φ (k a))
    (π : KeccakState → m KeccakState) (s : HashOutput)
include ret seq

/-- Interpreting the subtree computation interprets each primitive call. -/
theorem tree_natural (v : Values) (h i : Nat) :
    φ (tree π v h i) = tree (fun x ↦ φ (π x)) v h i := by
  simp only [tree, buildTreeWith_natural φ seq, seq, sequenceFin_natural φ ret seq,
    chainWalk_natural φ ret seq, leafHash_natural φ ret seq, tweakableHash, th_natural φ ret seq]

private theorem pk_natural (v : Values) :
    φ (publicKey π v) = publicKey (fun x ↦ φ (π x)) v := by
  simp only [publicKey, seq, tree_natural φ ret seq, ret]

/-- Interpreting the signer interprets its primitive oracle and preserves each table lookup. -/
theorem signature_natural (v : Values) (r : SigningRequest) :
    φ (signature π v r) = signature (fun x ↦ φ (π x)) v r := by
  simp only [signature, seq, searchRandomizers_natural φ ret seq, map_natural φ ret seq,
    messageDigest_natural φ ret seq]
  apply bind_congr
  intro x
  rcases x with _ | ⟨rho, digits⟩
  · exact ret _
  · simp only [seq, ret, sequenceFin_natural φ ret seq, chainWalk_natural φ ret seq,
      tree_natural φ ret seq]

private theorem keys_natural : φ (keysM π s) = keysM (fun x ↦ φ (π x)) s := by
  simp only [keysM, seq, ret, publicParameterOf_natural φ ret seq, treeNode_natural φ ret seq]

private theorem sig_natural (r : SigningRequest) :
    φ (sigM π s r) = sigM (fun x ↦ φ (π x)) s r := by
  simp only [sigM, signWithSchemeSeed, map_natural φ ret seq, seq,
    publicParameterOf_natural φ ret seq, otsSign_natural φ ret seq]
  apply bind_congr
  intro p
  apply congrArg
  apply bind_congr
  intro o
  cases o <;> simp only [ret, seq, treePath_natural φ ret seq]
end

/-- The table supplies the three derivations. Every other primitive query, including
internal sponge calls during key generation and signing, is issued by the program. -/
@[expose] def program (v : Values) (a : MasterSeed.Adversary) : Comp Bool :=
  play (publicKey queryPermutation v) (signature queryPermutation v) a

/-- Interpreting the table-based primitive program gives the original fixed-oracle game. -/
theorem program_interp (v : Values) (π : Perm) (a : MasterSeed.Adversary) :
    (program v a).interp (withPermutation π) = game v π a := by
  let run := fun {α} (c : Comp α) ↦ c.interp (withPermutation π)
  have ret {α} (x : α) : run (pure x) = pure x := rfl
  have seq {α β} (c : Comp α) (k : α → Comp β) : run (c >>= k) = run c >>= fun a ↦ run (k a) :=
    Free.interp_bind _ c k
  have qry (x : KeccakState) : run (queryPermutation x) = pure (π x) := Free.interp_ask _ _
  have liftSeq {α β} (x : Id α) (k : α → Id β) :
      (pure (x >>= k) : Coins β) = pure x >>= fun a ↦ pure (k a) := (pure_bind ..).symm
  apply play_congr
  · change run (publicKey queryPermutation v) = pure _
    rw [pk_natural (fun c ↦ run c) ret seq, funext qry, ← pk_natural (m := Id) (n := Coins)
      (fun x ↦ pure x) (fun _ ↦ rfl) liftSeq (fun x ↦ π x)]
  · intro r
    change run (signature queryPermutation v r) = pure _
    rw [signature_natural (fun c ↦ run c) ret seq, funext qry, ← signature_natural (m := Id) (n := Coins)
      (fun x ↦ pure x) (fun _ ↦ rfl) liftSeq (fun x ↦ π x)]

private theorem tree_cost (v : Values) (h i : Nat) :
    HonestWork.Uses (tree queryPermutation v h i) (235*2^h-1) := by
  induction h generalizing i with
  | zero =>
    unfold tree
    rw [buildTreeWith]
    exact (HonestWork.allChains _ 3 (fun _ ↦ HonestWork.chain ..)).bind fun _ ↦ HonestWork.leaf ..
  | succ n ih =>
    unfold tree at ih ⊢
    rw [buildTreeWith]
    have := Nat.two_pow_pos n
    refine ((ih (2*i)).bind (fun _ ↦ (ih (2*i+1)).bind (fun _ ↦ HonestWork.node ..))).mono ?_
    rw [pow_succ]
    omega

private theorem signature_cost (v : Values) (r : SigningRequest) :
    HonestWork.Uses (signature queryPermutation v r) (236*2^32) := by
  unfold signature
  refine ((HonestWork.search ..).bind (b := 216 + (235*(2^32-1)-32)) ?_).mono (by decide)
  intro o
  rcases o with _ | ⟨rho, digits⟩
  · trivial
  · apply (HonestWork.allChains _ 3 (fun i ↦ (HonestWork.chain ..).mono (Nat.le_of_lt_succ (digits i).isLt))).bind
    intro _
    apply Free.QueryCostAtMost.map
    exact (HonestWork.seqCost _ (fun i : Fin logLifetime ↦ 235*2^i.val-1)
      (fun i ↦ tree_cost v i.val _)).mono (by decide)

/-- Pathwise cost with the parameter, chain starts and randomizer bases already supplied. -/
theorem program_cost (v : Values) (a : MasterSeed.Adversary) (q R : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost SufCma.adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost SufCma.signingRequestCost R) :
    (program v a).QueryCostAtMost permutationCallCost (235*2^32-1 + (q + R*(236*2^32) + 120)) := by
  apply play_cost _ _ a q R _ _ _ (signature_cost v) hd hr
  exact Free.QueryCostAtMost.bind (b := 0) (tree_cost v logLifetime 0) (fun _ ↦ trivial)

/-- Looking up all honest derivations in the actual table preserves the distribution of the
full game for each fixed public permutation, including repeated signing requests. -/
theorem seeded_eq_game (π : Perm) (s : HashOutput) (a : MasterSeed.Adversary) :
    (seededGame s a).interp (withPermutation π) = game (values π s) π a := by
  let run := fun {α} (c : Comp α) ↦ c.interp (withPermutation π)
  have ret {α} (x : α) : run (pure x) = pure x := rfl
  have seq {α β} (c : Comp α) (k : α → Comp β) : run (c >>= k) = run c >>= fun a ↦ run (k a) :=
    Free.interp_bind _ c k
  have qry (x : KeccakState) : run (queryPermutation x) = pure (π x) := Free.interp_ask _ _
  have liftSeq {α β} (x : Id α) (k : α → Id β) :
      (pure (x >>= k) : Coins β) = pure x >>= fun a ↦ pure (k a) := (pure_bind ..).symm
  apply seededGame_congr
  · change run (keysM queryPermutation s) = pure _
    rw [keys_natural (fun c ↦ run c) ret seq, funext qry, ← keys_natural (m := Id) (n := Coins)
      (fun x ↦ pure x) (fun _ ↦ rfl) liftSeq (fun x ↦ π x)]
    simp only [keysM, bind_id, pure_id, parameter_spec, tree_spec, publicKey]
  · intro r
    change run (sigM queryPermutation s r) = pure _
    rw [sig_natural (fun c ↦ run c) ret seq, funext qry, ← sig_natural (m := Id) (n := Coins)
      (fun x ↦ pure x) (fun _ ↦ rfl) liftSeq (fun x ↦ π x)]
    simp only [sigM, bind_id, map_id, parameter_spec, sign_spec]

end LeanXmss.DerivationTable
