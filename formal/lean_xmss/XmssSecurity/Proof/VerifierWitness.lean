module

public import Common.WithHash
import Common.SchemeNaturality
import Common.Codec
import Common.SequenceFin
import LeanXmss.Code

/-!
# Query witnesses in the leanXMSS hash verifier

For a fixed hash function, follow the verifier back from an accepted root. Two paths that
meet after supplying different children identify the exact node inputs whose truncated
hashes coincide. The same argument applies to the leaf and each addressed chain step.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig
open HashSig.OverPermutation OracleComp Verification

abbrev Hash := QueryImpl HashSpec Id

/-- The 144 bits of the raw oracle answer used by verification. -/
@[expose] def output (h : Hash) (a : HashInput) : Digest := (h a).extractLsb' 0 144

/-- Distinct physical query inputs with equal truncated answers. -/
@[expose] def Hit (h : Hash) (a b : HashInput) : Prop := a ≠ b ∧ output h a = output h b

/-- Evaluating a tweakable hash uses the low 144 bits at its physical address. -/
theorem eval_hash (h : Hash) (p : PublicParameter) (d : HashDomain) (xs : HashInput) :
    simulateQ h (tweakableHashWithHash p d xs) = output h (thInput p (hashDomainFields d) xs) := by
  simp only [thWithHash, oracleHashWithHash, simulateQ_bind, simulateQ_pure, simulateQ_HasQuery_query]
  rfl

private theorem digestBytes_inj {x y : Digest} (eq : littleEndianBytes 18 x = littleEndianBytes 18 y) : x = y := by
  exact (ofLittleEndianBytes_littleEndianBytes_digest x).symm.trans
    ((congrArg (ofLittleEndianBytes 18) eq).trans (ofLittleEndianBytes_littleEndianBytes_digest y))

/-- The packed child payload uniquely determines the left and right digest. -/
theorem eq_children_of_nodePayload_eq {x y u v : Digest} (eq : nodePayload x y = nodePayload u v) :
    x = u ∧ y = v := by
  obtain ⟨left, right⟩ := List.append_inj eq
    ((length_littleEndianBytes 18 x).trans (length_littleEndianBytes 18 u).symm)
  exact ⟨digestBytes_inj left, digestBytes_inj right⟩

private theorem ends_inj {x y : ChainIndex → Digest} (eq : digestsPayload x = digestsPayload y) : x = y := by
  simpa only [digestsOfPayload_digestsPayload] using congrArg (digestsOfPayload chainCount) eq

/-- Physical chain-step query at a given position and value. -/
@[expose] def chainInput (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) (s : ChainStep) (v : Digest) :=
  thInput p (hashDomainFields (.chain k i s)) (littleEndianBytes 18 v)

/-- Iterate the verifier's chain oracle with a fixed hash function. -/
@[expose] def walk (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) :=
  walkChain (m := Id) fun (s : ChainStep) v ↦ output h (chainInput p k i s v)

/-- An additional WOTS step queries the addressed input at the current chain value. -/
theorem walk_succ (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (a n : Nat) (x : Digest) (lt : a+n < 3) :
    walk h p k i a (n+1) x = output h (chainInput p k i ⟨a+n, lt⟩ (walk h p k i a n x)) := by
  change a+n < HashSig.chainLength - 1 at lt
  simp only [walk, walkChain, lt, dite_true, Common.bind_id]

/-- Following two different values along the same chain segment to an equal endpoint
identifies a differing pair of inputs at the precise step where the walks meet. -/
theorem chain_witness (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (a n : Nat) (x y : Digest) (range : a+n ≤ 3)
    (meet : walk h p k i a n x = walk h p k i a n y) :
    x = y ∨ ∃ j : Fin n, ∃ lt : a + j.val < 3,
      Hit h (chainInput p k i ⟨_,lt⟩ (walk h p k i a j.val x))
        (chainInput p k i ⟨_,lt⟩ (walk h p k i a j.val y)) := by
  induction n with
  | zero => exact Or.inl meet
  | succ n ih =>
    have lt : a+n < 3 := by omega
    by_cases same : walk h p k i a n x = walk h p k i a n y
    · rcases ih (by omega) same with eq | ⟨j,b,hit⟩
      · exact Or.inl eq
      · exact Or.inr ⟨j.castSucc, b, hit⟩
    · refine Or.inr ⟨Fin.last n, lt, fun eq ↦ same (digestBytes_inj ?_), ?_⟩
      · simpa only [chainInput, thInput, hasherInput, List.append_cancel_left_eq,
          Fin.val_last] using eq
      · simpa only [Fin.val_last, walk_succ h p k i a n _ lt] using meet

/-- Physical hash input at a Merkle node with the children ordered by the leaf index. -/
@[expose] def pathInput (p : PublicParameter) (k : LeafIndex) (l : Nat) (cur sibling : Digest) :=
  thInput p (hashDomainFields (.node (l+1) (k.val / 2^(l+1))))
    (if k.val.testBit l then nodePayload sibling cur else nodePayload cur sibling)

/-- Intermediate digests at successive levels of the verifier's authentication path. -/
@[expose] def fold (h : Hash) (p : PublicParameter) (k : LeafIndex) (path : Nat → Digest) :
    Nat → Digest → Digest
  | 0, v => v
  | l+1, v => output h (pathInput p k l (fold h p k path l v) (path l))

/-- An equal root forces equal starting leaves and siblings, or a collision between the
actual physical inputs at a level of the two paths. -/
theorem path_witness (h : Hash) (p : PublicParameter) (k : LeafIndex) (s t : Nat → Digest)
    (v w : Digest) (n : Nat) (meet : fold h p k s n v = fold h p k t n w) :
    (v = w ∧ ∀ l < n, s l = t l) ∨ ∃ l < n,
      Hit h (pathInput p k l (fold h p k s l v) (s l)) (pathInput p k l (fold h p k t l w) (t l)) := by
  induction n with
  | zero => exact Or.inl ⟨meet, by omega⟩
  | succ n ih =>
    by_cases eq : pathInput p k n (fold h p k s n v) (s n) = pathInput p k n (fold h p k t n w) (t n)
    · simp only [pathInput, thInput, hasherInput, List.append_cancel_left_eq] at eq
      have both : fold h p k s n v = fold h p k t n w ∧ s n = t n := by
        split at eq
        · exact (eq_children_of_nodePayload_eq eq).symm
        · exact eq_children_of_nodePayload_eq eq
      rcases ih both.1 with ⟨leaf,prev⟩ | ⟨l,lt,hit⟩
      · refine Or.inl ⟨leaf, fun l hl ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt | rfl
        · exact prev l lt
        · exact both.2
      · exact Or.inr ⟨l, by omega, hit⟩
    · exact Or.inr ⟨n, by omega, eq, meet⟩

/-- Interpret the actual signing or verification chain in a fixed hash oracle. -/
theorem eval_walk (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (a n : Nat) (x : Digest) :
    simulateQ h (chainWalkWithHash p k i a n x) = walk h p k i a n x := by
  unfold chainWalkWithHash walk
  rw [walkChain_natural (fun z ↦ simulateQ h z) (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..)]
  simp only [eval_hash, chainInput]

/-- Consecutive WOTS walks compose when the second starts at the first walk’s depth. -/
theorem walk_join (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (a b : Nat) (x : Digest) :
    walk h p k i a b (walk h p k i 0 a x) = walk h p k i 0 (a+b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold walk at *
    simp only [walkChain, Common.bind_id, ih, Nat.zero_add]
    rfl

/-- All 72 chain endpoints are compressed at one leaf address. -/
@[expose] def leafInput (p : PublicParameter) (k : LeafIndex) (ends : ChainIndex → Digest) :=
  thInput p (hashDomainFields (.leaf k)) (digestsPayload ends)

/-- At a fixed leaf the hash input uniquely identifies the entire vector of chain endpoints. -/
theorem leafInput_inj {p : PublicParameter} {k : LeafIndex} {x y : ChainIndex → Digest}
    (eq : leafInput p k x = leafInput p k y) : x = y :=
  ends_inj (by simpa only [leafInput, thInput, hasherInput, List.append_cancel_left_eq] using eq)

/-- A differing opening at the signed depth that recovers the reference endpoint gives
a collision on a remaining step of that chain. -/
theorem chain_hit_of_mismatch (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (digit : WinternitzDigit) (v : Digest) (chain : Nat → Digest)
    (trajectory : ∀ n, n ≤ 3 → walk h p k i 0 n (chain 0) = chain n)
    (different : v ≠ chain digit.val)
    (endpoint : walk h p k i digit.val (3 - digit.val) v = chain 3) :
    ∃ j : Fin (3 - digit.val), ∃ lt : digit.val + j.val < 3,
      Hit h (chainInput p k i ⟨_,lt⟩ (walk h p k i digit.val j.val v))
        (chainInput p k i ⟨_,lt⟩ (chain (digit.val + j.val))) := by
  have depth : digit.val ≤ 3 := by have bound : digit.val < 4 := digit.isLt; omega
  have limit := Nat.add_sub_of_le depth
  have segment (n : Nat) (hn : digit.val + n ≤ 3) :
      walk h p k i digit.val n (chain digit.val) = chain (digit.val+n) := by
    rw [← trajectory _ depth, walk_join, trajectory _ hn]
  have meet := endpoint.trans ((segment _ limit.le).trans (congrArg chain limit)).symm
  obtain ⟨j,lt,ne,eq⟩ := (chain_witness h p k i _ _ _ _ limit.le meet).resolve_left different
  exact ⟨j,lt,by simpa only [Hit, segment _ lt.le] using And.intro ne eq⟩

/-- Leaf compression in the oracle simulator evaluates the physical leaf query. -/
theorem eval_leaf (h : Hash) (p : PublicParameter) (k : LeafIndex) (ends : ChainIndex → Digest) :
    simulateQ h (leafHashWithHash p k ends) = output h (leafInput p k ends) :=
  eval_hash h p (.leaf k) _

/-- The message and randomizer bytes supplied to the verifier's first hash. -/
abbrev messageInput (p : PublicParameter) (root : Digest) (k : LeafIndex) (m : Message) (r : Randomizer) :=
  digestInput r p root m k

/-- Evaluation of the packed message query includes the public root in the hash input. -/
theorem eval_message (h : Hash) (p root : Digest) (k : LeafIndex) (m : Message) (rho : Randomizer) :
    simulateQ h (messageDigestWithHash p root k m rho) = output h (messageInput p root k m rho) := by
  simp only [messageDigestWithHash, oracleHashWithHash, simulateQ_bind, simulateQ_HasQuery_query, simulateQ_pure]
  unfold output
  rfl

/-- Extend the wire-format authentication path to the natural-level indexing used in the fold. -/
@[expose] def sibling (path : Fin logLifetime → Digest) (l : Nat) := if hl : l < logLifetime then path ⟨l,hl⟩ else 0

/-- Chain endpoints computed by the submitted openings and the decoded message. -/
@[expose] def recovered (h : Hash) (p : PublicParameter) (sig : SignatureFields) (digits : Encoding) (i : ChainIndex) :=
  walk h p sig.leafIndex i (digits i).val (3-(digits i).val) (sig.chainValues i)

/-- Root from fully evaluating honest chains and folding their leaf with the indicated siblings. -/
@[expose] def referenceRoot (h : Hash) (p : PublicParameter) (k : LeafIndex) (starts : ChainIndex → Digest)
    (path : Fin logLifetime → Digest) :=
  fold h p k (sibling path) logLifetime (output h (leafInput p k (fun i ↦ walk h p k i 0 3 (starts i))))

private theorem eval_fold (h : Hash) (p : PublicParameter) (k : LeafIndex) (path : Fin logLifetime → Digest)
    (n : Nat) (x : Digest) :
    simulateQ h (treeFoldWithHash p k path n x) = fold h p k (sibling path) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold treeFoldWithHash at ih ⊢
    rw [foldPath, simulateQ_bind]
    simp only [Common.bind_id, ih, eval_hash, fold, pathInput, sibling]

/-- The path digests are the deterministic fold with the scheme's node payload and addresses. -/
theorem fold_eq (h : Hash) (p : PublicParameter) (k : LeafIndex) (s : Nat → Digest) (n : Nat) (v : Digest) :
    fold h p k s n v = foldPath (m := Id)
      (fun l j xs ↦ output h (thInput p (hashDomainFields (.node (l+1) j)) xs)) k.val s n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fold, pathInput, foldPath, Common.bind_id, ih]

attribute [local irreducible] walk fold treeFoldWithHash Codeword.decode output

/-- Evaluating the fixed-size vector of hash computations evaluates each component. -/
theorem eval_sequence {n : Nat} (h : Hash) (f : Fin n → OracleComp HashSpec Digest) :
    simulateQ h (sequenceFin f) = (fun i ↦ simulateQ h (f i)) := by
  rw [sequenceFin_natural (fun z ↦ simulateQ h z) (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..),
      Common.sequence_id]

/-- Decode and root equality forced by acceptance of the actual hash-oracle verifier. -/
theorem accepted_root (h : Hash) (pk : PublicKeyFields) (m : Message) (sig : SignatureFields)
    (ok : simulateQ h (verifyWithHash pk m sig) = true) :
    ∃ d : Encoding, Codeword.decode (output h (messageInput pk.parameter pk.root sig.leafIndex m sig.randomizer)) = some d ∧
      fold h pk.parameter sig.leafIndex (sibling sig.authenticationPath) logLifetime
        (output h (leafInput pk.parameter sig.leafIndex (recovered h pk.parameter sig d))) = pk.root := by
  simp only [verifyWithHash, otsLeafWithHash, simulateQ_bind, Common.bind_id, eval_message h pk.parameter pk.root sig.leafIndex m sig.randomizer] at ok
  cases dec : Codeword.decode (output h (messageInput pk.parameter pk.root sig.leafIndex m sig.randomizer)) with
  | none => simp only [dec, simulateQ_pure, Common.pure_id] at ok; contradiction
  | some d =>
    refine ⟨d,rfl,?_⟩
    simp only [dec, simulateQ_bind, eval_sequence, Common.bind_id, recoverChainWithHash, eval_walk, leafHashWithHash,
      eval_hash, simulateQ_pure, Common.pure_id, eval_fold] at ok
    exact of_decide_eq_true ok

/-- An opening that differs from its honest value, selected before any verification
chain is evaluated. Identical vectors use a default index. -/
noncomputable def mismatchIndex (submitted honest : ChainIndex → Digest) : ChainIndex := by
  classical exact if h : ∃ i, submitted i ≠ honest i then h.choose else ⟨0,by decide⟩

theorem mismatchIndex_spec (submitted honest : ChainIndex → Digest)
    (h : ∃ i, submitted i ≠ honest i) :
    submitted (mismatchIndex submitted honest) ≠ honest (mismatchIndex submitted honest) := by
  classical simpa only [mismatchIndex, dite_eq_left h] using h.choose_spec

/-- Collision witnesses at an authentication node, the leaf, or an addressed chain step.
Each attempted input is computed from the submitted signature. Each target is the honest input
at the corresponding location. -/
def StructuralHit (h : Hash) (p : PublicParameter) (sig : SignatureFields) (d : Encoding)
    (starts : ChainIndex → Digest) (path : Fin logLifetime → Digest) : Prop :=
  let k := sig.leafIndex
  let ends := fun i ↦ walk h p k i 0 3 (starts i)
  let got := recovered h p sig d
  let actual := leafInput p k got
  let honest := leafInput p k ends
  (∃ l < logLifetime, Hit h
    (pathInput p k l (fold h p k (sibling sig.authenticationPath) l (output h actual)) (sibling sig.authenticationPath l))
    (pathInput p k l (fold h p k (sibling path) l (output h honest)) (sibling path l))) ∨
  Hit h actual honest ∨
  ∃ i, i = mismatchIndex sig.chainValues (fun t ↦ walk h p k t 0 (d t).val (starts t)) ∧
    ∃ j : Fin (3-(d i).val), ∃ lt : (d i).val + j.val < 3,
    Hit h (chainInput p k i ⟨_,lt⟩ (walk h p k i (d i).val j.val (sig.chainValues i)))
      (chainInput p k i ⟨_,lt⟩ (walk h p k i 0 ((d i).val+j.val) (starts i)))

/-- At an accepted root, a discrepancy in the submitted path or any chain opening gives a
specific verification query with a colliding truncated answer. -/
theorem classify_openings (h : Hash) (p : PublicParameter) (m : Message) (sig : SignatureFields)
    (starts : ChainIndex → Digest) (path : Fin logLifetime → Digest)
    (ok : simulateQ h (verifyWithHash ⟨referenceRoot h p sig.leafIndex starts path,p⟩ m sig) = true) :
    ∃ d, Codeword.decode (output h (messageInput p (referenceRoot h p sig.leafIndex starts path) sig.leafIndex m sig.randomizer)) = some d ∧
      (StructuralHit h p sig d starts path ∨
        sig.authenticationPath = path ∧ ∀ i, sig.chainValues i = walk h p sig.leafIndex i 0 (d i).val (starts i)) := by
  obtain ⟨d,dec,root⟩ := accepted_root _ _ _ _ ok
  refine ⟨d,dec,?_⟩
  let k := sig.leafIndex
  let got := recovered h p sig d
  let ends := fun i ↦ walk h p k i 0 3 (starts i)
  rcases path_witness h p k (sibling sig.authenticationPath) (sibling path)
      (output h (leafInput p k got)) (output h (leafInput p k ends)) logLifetime root with ⟨leaf,sibs⟩ | hit
  · by_cases eq : leafInput p k got = leafInput p k ends
    · have endpoints : got = ends := leafInput_inj eq
      by_cases aligned : ∀ i, sig.chainValues i = walk h p k i 0 (d i).val (starts i)
      · refine Or.inr ⟨funext fun i ↦ ?_,aligned⟩
        simpa only [sibling, i.isLt, dite_true] using sibs i.val i.isLt
      · let actual := fun t ↦ walk h p k t 0 (d t).val (starts t)
        let i := mismatchIndex sig.chainValues actual
        have ne := mismatchIndex_spec sig.chainValues actual (Classical.not_forall.mp aligned)
        exact Or.inl (Or.inr (Or.inr ⟨i, rfl,
          chain_hit_of_mismatch h p k i (d i) _ (fun n => walk h p k i 0 n (starts i))
            (fun n _ => congrArg (walk h p k i 0 n) (show walk h p k i 0 0 (starts i) = starts i by unfold walk; rfl))
            ne (congrFun endpoints i)⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨eq,leaf⟩))
  · exact Or.inl (Or.inl hit)

end LeanXmss.VerifierWitness
end
