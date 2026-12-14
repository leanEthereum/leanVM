module

public import LeanSphincs.Proof.Scheme.Layout
public import LeanSphincs.Proof.Scheme.Code
public import LeanSphincs.Proof.Scheme.Correctness

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Keccak-f permutations of the verifier's hash inputs. A call of Keccak-256 on `L` bytes costs
`L / 136 + 1` permutations (`callCost`). A tweakable input `P ‖ ADRS ‖ payload` has `n + 22 + payload`
bytes: 58 for a chain step and a FORS leaf, 62 for an encoding, 76 for a node, 328 for the FORS key,
688 for a one-time leaf. The digest's input has `3 n + 78 = 132` bytes. -/

open OracleComp OracleSpec Finset

namespace leanSphincs.Cost

variable [Params]

open Concrete

/-- Keccak-f permutations of a call of Keccak-256 on an `n`-byte input: the rate is 136 bytes, and
the padding takes at least one byte. -/
def callCost (n : Nat) : Nat := n / 136 + 1

/-- Keccak-f permutations of a SHAKE256 call on an `n`-byte input read to `read`: those of the
input, and one more per further block of 136 bytes read. On the scheme's inputs of 72 bytes: 1 for
the key derivation, 5 for a WOTS+C key, 136 for a FORS tree, 2 for the surrogates of the standard users. -/
def shakeCallCost (n : Nat) (read : ShakeRead) : Nat := callCost n + (read.blocks - 1)

/-- The hash inputs of the run under an answer function. -/
def hashTrace {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    List HashInput := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- The Keccak-f permutations of the hash inputs of a run. -/
def compressions {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) : Nat :=
  ((hashTrace f oa).map (fun input => callCost input.length)).sum

@[simp] theorem hashTrace_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    hashTrace f (pure x) = [] := rfl

@[simp] theorem hashTrace_query_bind {α : Type} (f : QueryImpl HashSpec Id)
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) :
    hashTrace f (liftM (HashSpec.query input) >>= next) =
      input :: hashTrace f (next (f input)) := by
  simp [hashTrace]
  rfl

theorem hashTrace_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashTrace f (oa >>= next) = hashTrace f oa ++
      hashTrace f (next (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind input rest ih =>
      rw [bind_assoc, hashTrace_query_bind, hashTrace_query_bind, ih,
        evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input, List.cons_append]

@[simp] theorem compressions_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    compressions f (pure x) = 0 := rfl

theorem compressions_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    compressions f (oa >>= next) = compressions f oa +
      compressions f (next (evalWithAnswerFn f oa)) := by
  simp [compressions, hashTrace_bind]

@[simp] theorem compressions_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    compressions f (oracleHash input : OracleComp HashSpec HashOutput) = callCost input.length := by
  have h := hashTrace_query_bind f input pure
  rw [bind_pure, hashTrace_pure] at h
  simp [compressions, oracleHash, h]

theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = hashBytes + 22 + payload.length := by
  simp [tweakableHashInput, tweakBytes, fieldBytes_length, bytesLE_length]
  omega

theorem compressions_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    compressions f (Concrete.tweakableHash parameter domain payload) =
      callCost (hashBytes + 22 + payload.length) := by
  rw [Concrete.tweakableHash, compressions_bind, compressions_oracleHash,
    compressions_pure, Nat.add_zero, tweakableHashInput_length]

theorem compressions_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    compressions f (sequenceFin computation) = ∑ i : Fin n, compressions f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      rw [sequenceFin, compressions_bind]
      simp only [compressions_bind, compressions_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

/-- A chain step (and a FORS leaf) hashes `2 n + 22` bytes, a node `3 n + 22`: one permutation each. -/
abbrev stepCost : Nat := callCost (hashBytes + 22 + hashBytes)
abbrev nodeCost : Nat := callCost (hashBytes + 22 + (hashBytes + hashBytes))

theorem compressions_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    compressions f (chainWalk parameter lay tree leaf chain start steps value) = steps * stepCost := by
  induction steps with
  | zero => simp [chainWalk]
  | succ steps ih =>
      rw [chainWalk, compressions_bind, dite_eq_left (by omega),
        compressions_tweakableHash, bytesLE_length, ih (by omega), Nat.succ_mul]

@[simp] theorem compressions_recoverChain (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (digit : Digit) (value : Digest) :
    compressions f (recoverChain parameter lay tree leaf chain digit value) =
      (chainLength - 1 - digit.val) * stepCost := by
  apply compressions_chainWalk
  have := digit.isLt
  omega

@[simp] theorem compressions_leafHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    compressions f (leafHash parameter lay tree leaf endpoints) = callCost (hashBytes + 22 + hashBytes * numChains) := by
  rw [leafHash, compressions_tweakableHash, leafPayload, digest_vector_length, Nat.mul_comm]

theorem rootsPayload_length (roots : FTree → Digest) : (rootsPayload roots).length = hashBytes * forsTrees := by
  rw [rootsPayload, digest_vector_length, Nat.mul_comm]

theorem rootPayload_length (root : Digest) : (rootPayload root).length = hashBytes := by
  simp [rootPayload, bytesLE_length]

theorem compressions_encode (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (hlen : message.length = hashBytes) :
    compressions f (encode parameter lay tree leaf message counter) = callCost (hashBytes + 22 + (hashBytes + 4)) := by
  rw [encode, compressions_bind, compressions_oracleHash, tweakableHashInput_length]
  simp only [List.length_append, bytesBE_length, hlen, compressions_pure, Nat.add_zero]

theorem compressions_treeFold (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (path : Nat → Digest)
    (levels : Nat) (value : Digest) :
    compressions f (treeFold parameter lay tree leaf path levels value) = levels * nodeCost := by
  induction levels with
  | zero => simp [treeFold]
  | succ levels ih =>
      rw [treeFold, compressions_bind, ih, Nat.succ_mul]
      dsimp only
      split <;> rw [compressions_tweakableHash] <;> simp [nodePayload, bytesLE_length]

/-- One FORS tree: the leaf and `a` folds up to the root. -/
def treeCost : Nat := stepCost + forsHeight * nodeCost

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)

@[simp] theorem compressions_forsLeafHash (leaf : FLeaf) (secret : Digest) :
    compressions f (forsLeafHash parameter index κ leaf secret) = stepCost := by
  rw [forsLeafHash, compressions_tweakableHash, bytesLE_length]

theorem compressions_forsFold (leaf : FLeaf) (path : Fin forsHeight → Digest)
    (levels : Nat) (hlevels : levels ≤ forsHeight) (value : Digest) :
    compressions f (forsFold parameter index κ leaf path levels value) = levels * nodeCost := by
  induction levels with
  | zero => simp [forsFold]
  | succ levels ih =>
      rw [forsFold, compressions_bind, ih (by omega), dite_eq_left (by omega), Nat.succ_mul]
      dsimp only
      split <;> rw [compressions_tweakableHash] <;> simp [nodePayload, bytesLE_length]

@[simp] theorem compressions_treeRecover (leaf : FLeaf) (opening : TreeOpening) :
    compressions f (treeRecover parameter index κ leaf opening) = treeCost := by
  rw [treeRecover, compressions_bind, compressions_forsLeafHash,
    compressions_forsFold f parameter index κ _ _ _ le_rfl, treeCost]

end Tree

@[simp] theorem compressions_forsRecover (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    compressions f (forsRecover parameter index leaves opening) =
      forsTrees * treeCost + callCost (hashBytes + 22 + hashBytes * forsTrees) := by
  rw [forsRecover, compressions_bind, compressions_sequenceFin, forsRootsHash,
    compressions_tweakableHash, rootsPayload_length]
  simp only [compressions_treeRecover, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem messageDigestInput_length (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    (messageDigestInput parameter root message randomness).length = 3 * hashBytes + 78 := by
  simp only [messageDigestInput, framedMessage, messageContext, seedTag, List.length_append, bytesLE_length,
    bytesBE_length, List.length_cons, List.length_nil]
  omega

@[simp] theorem compressions_messageDigest (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    compressions f (messageDigest parameter root message randomness) =
      digestCalls * callCost (3 * hashBytes + 78) := by
  simp only [messageDigest, compressions_bind, compressions_sequenceFin, messageDigestCall,
    compressions_oracleHash, messageDigestInput_length, compressions_pure, Nat.add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem encode_valid (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (word : Encoding)
    (hword : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some word) : TargetSum.Valid word := by
  simp only [encode, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hword
  unfold TargetSum.decodeOutput at hword
  split at hword
  next hvalid =>
    cases Option.some.inj hword
    exact hvalid
  next => simp at hword

/-- After an admissible encoding: the encoding, the `v (w - 1) - T = 200` chain steps, the leaf. -/
def otsCost : Nat :=
  callCost (hashBytes + 22 + (hashBytes + 4)) + Completeness.verifierChainSteps * stepCost + callCost (hashBytes + 22 + hashBytes * numChains)

/-- Recovery spends `otsCost` after an admissible encoding, the encoding alone on rejection. -/
theorem compressions_otsLeaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (values : ChainIndex → Digest) (hlen : message.length = hashBytes) :
    compressions f (otsLeaf parameter lay tree leaf message counter values) =
      if (evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
        : OracleComp HashSpec (Option Digest))).isSome then otsCost
      else callCost (hashBytes + 22 + (hashBytes + 4)) := by
  cases henc : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) with
  | none =>
      simp only [otsLeaf, compressions_bind, compressions_encode f _ _ _ _ _ _ hlen,
        evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, compressions_pure, Nat.add_zero]
  | some word =>
      have hvalid := encode_valid f parameter lay tree leaf message counter word henc
      simp only [otsLeaf, compressions_bind, compressions_encode f _ _ _ _ _ _ hlen,
        evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte,
        compressions_sequenceFin, compressions_recoverChain, compressions_leafHash,
        compressions_pure, Nat.add_zero, ← Finset.sum_mul,
        Completeness.verification_chain_steps word hvalid, otsCost]
      ring

/-- One layer of the walk: the one-time recovery of its message and the fold of its path. -/
def layerCost (lay : Layer) : Nat :=
  otsCost + layerHeight lay * nodeCost

attribute [local irreducible] otsLeaf encode sequenceFin chainWalk recoverChain leafHash
  forsRecover treeFold messageDigest

/-- The walk from the layer `k` steps above the bottom costs the sum of its layers when it accepts,
at most that sum otherwise. -/
theorem compressions_verifyLayers (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (signature : Signature) :
    ∀ n k (message : HashInput), k + n = numLayers → 0 < n → message.length = hashBytes →
      (compressions f (verifyLayers parameter index signature n message) ≤
        ∑ j ∈ Finset.Ico k numLayers, layerCost (layerUp j)) ∧
      ((evalWithAnswerFn f (verifyLayers parameter index signature n message
          : OracleComp HashSpec (Option Digest))).isSome →
        compressions f (verifyLayers parameter index signature n message) =
          ∑ j ∈ Finset.Ico k numLayers, layerCost (layerUp j)) := by
  intro n
  induction n with
  | zero => intro k _ _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
      intro k message hkn _ hlen
      have hn : n < numLayers := by omega
      have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
        apply Fin.ext; simp only [layerUp]; omega
      have hsplit : ∑ j ∈ Finset.Ico k numLayers, layerCost (layerUp j) =
          layerCost (layerUp k) + ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost (layerUp j) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [verifyLayers, dite_eq_left hn, hlay, compressions_bind, compressions_otsLeaf f _ _ _ _ _ _ _ hlen]
      simp only [evalWithAnswerFn_bind]
      cases hleaf : evalWithAnswerFn f (otsLeaf parameter (layerUp k) (treeIndexAt index (layerUp k))
          (leafIndexAt index (layerUp k)) message (signature.layers (layerUp k)).counter
          (signature.layers (layerUp k)).chainValues : OracleComp HashSpec (Option Digest)) with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure,
            compressions_pure, Nat.add_zero, IsEmpty.forall_iff, and_true]
          rw [hsplit, layerCost, otsCost]
          omega
      | some value =>
          simp only [Option.isSome_some, ↓reduceIte, compressions_bind, compressions_treeFold]
          by_cases hzero : n = 0
          · subst hzero
            have hk : k + 1 = numLayers := by omega
            simp only [↓reduceIte, compressions_pure, evalWithAnswerFn_pure, Option.isSome_some,
              Nat.add_zero, forall_const, evalWithAnswerFn_bind]
            have hrest : ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost (layerUp j) = 0 := by
              rw [hk, Finset.Ico_self, Finset.sum_empty]
            rw [hsplit, hrest, layerCost]
            exact ⟨le_of_eq (by ring), by ring⟩
          · simp only [hzero, ↓reduceIte]
            obtain ⟨hle, heq⟩ := ih (k + 1) _ (by omega) (Nat.pos_of_ne_zero hzero)
              (rootPayload_length (evalWithAnswerFn f (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath signature (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest)))
            rw [hsplit, layerCost]
            refine ⟨by omega, fun hsome => ?_⟩
            simp only [evalWithAnswerFn_bind] at hsome
            rw [heq hsome]
            ring

/-- The cost of an accepted verification, in Keccak-f permutations: the digest call, FORS (per tree
the leaf and `a` nodes, then `T_k` over the `k` roots), at every layer the encoding, the
`v (w - 1) - T` chain steps and the one-time leaf, and one node per level of the hypertree: 829. -/
def verifyCost : Nat :=
  digestCalls * callCost (3 * hashBytes + 78) + forsTrees * treeCost + callCost (hashBytes + 22 + hashBytes * forsTrees) +
    numLayers * callCost (hashBytes + 22 + (hashBytes + 4)) +
    numLayers * (Completeness.verifierChainSteps * stepCost + callCost (hashBytes + 22 + hashBytes * numChains)) +
    totalHeight * nodeCost

theorem sum_layerCost :
    ∑ j ∈ Finset.Ico 0 numLayers, layerCost (layerUp j) =
      numLayers * callCost (hashBytes + 22 + (hashBytes + 4)) +
        numLayers * (Completeness.verifierChainSteps * stepCost + callCost (hashBytes + 22 + hashBytes * numChains)) +
        totalHeight * nodeCost := by
  have hheights : ∑ j ∈ Finset.Ico 0 numLayers, layerHeight (layerUp j) = totalHeight := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range (fun j => layerHeight (layerUp j))]
    rw [Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  simp only [layerCost, otsCost, Finset.sum_add_distrib, ← Finset.sum_mul, hheights,
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
  ring

attribute [local semireducible] Concrete.verify

/-- The Keccak-f permutations of one verification. -/
def verifyCompressions (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Nat :=
  compressions f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

theorem verify_compressions_split (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verifyCompressions f pk message signature =
      digestCalls * callCost (3 * hashBytes + 78) + (forsTrees * treeCost + callCost (hashBytes + 22 + hashBytes * forsTrees)) +
        compressions f (verifyLayers pk.parameter
          (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
            signature.randomness : OracleComp HashSpec MessageDigest))) signature numLayers
          (rootPayload (evalWithAnswerFn f (forsRecover pk.parameter
            (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest)))
            (digestLeaves (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest))) signature.fors
            : OracleComp HashSpec ForsKey)))) := by
  rw [verifyCompressions, Concrete.verify, compressions_bind, compressions_messageDigest,
    compressions_bind, compressions_forsRecover, compressions_bind]
  split <;> simp only [compressions_pure] <;> ring

/-- Every accepted signature costs exactly `verifyCost` Keccak-f permutations. -/
theorem verification_compressions (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature)
    (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = verifyCost := by
  rw [verify_compressions_split]
  set digest := evalWithAnswerFn f (messageDigest pk.parameter pk.root message
    signature.randomness : OracleComp HashSpec MessageDigest)
  set key := evalWithAnswerFn f (forsRecover pk.parameter (digestIndex digest) (digestLeaves digest)
    signature.fors : OracleComp HashSpec ForsKey)
  have hwalk := compressions_verifyLayers f pk.parameter (digestIndex digest) signature numLayers 0
    (rootPayload key) (Nat.zero_add _) numLayers_pos (rootPayload_length key)
  simp only [Concrete.verify, evalWithAnswerFn_bind] at haccept
  split at haccept
  next root hroot =>
    rw [hwalk.2 (by rw [hroot]; rfl), sum_layerCost, verifyCost]
    ring
  next => simp at haccept

end leanSphincs.Cost
