module

public import XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.VerifierWitness
import all Common.WithHash

/-! # Physical hash inputs read during packed verification -/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation Verification Common OracleComp
set_option backward.isDefEq.respectTransparency false
private theorem chain_step_read (h : Hash) (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (start n j : Nat) (v : Digest) (before : j < n) (short : start+j < 3) :
    Read h (chainInput p k i ⟨_,short⟩ (walk h p k i start j v)) (chainWalkWithHash p k i start n v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold chainWalkWithHash
    rw [walkChain]
    apply (read_bind ..).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
    · exact Or.inl (ih lt)
    · right
      change Read h _ (if hs : start+j < HashSig.chainLength-1 then _ else _)
      rw [dite_eq_left (show start+j < HashSig.chainLength-1 from short)]
      change Read h _ (tweakableHashWithHash p (.chain k i ⟨_,short⟩)
        (littleEndianBytes 18 (simulateQ h (chainWalkWithHash p k i start j v))))
      rw [eval_walk]
      exact read_hash ..

private theorem path_step_read (h : Hash) (p : PublicParameter) (k : LeafIndex) (path : Fin logLifetime → Digest)
    (n l : Nat) (v : Digest) (before : l < n) :
    Read h (pathInput p k l (fold h p k (sibling path) l v) (sibling path l)) (treeFoldWithHash p k path n v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold treeFoldWithHash
    rw [foldPath]
    apply (read_bind ..).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
    · exact Or.inl (ih lt)
    · right
      have arg := eval_fold h p k path l v
      unfold treeFoldWithHash at arg
      rw [arg]
      exact read_hash h p (.node (l+1) (k.val/2^(l+1))) _

attribute [local irreducible] Codeword.decode walk fold treeFoldWithHash

theorem packed_verify_reads (h : Hash) (pk : PublicKeyFields) (m : Message) (s : SignatureFields) (d : Encoding)
    (dec : Codeword.decode (output h (messageInput pk.parameter pk.root s.leafIndex m s.randomizer)) = some d) :
    let p := pk.parameter
    let k := s.leafIndex
    let leaf := leafInput p k (recovered h p s d)
    let ver := verifyWithHash (m := OracleComp HashSpec) pk m s
    Read h leaf ver ∧
      (∀ i j (_ : j < 3-(d i).val) (short : (d i).val+j < 3),
        Read h (chainInput p k i ⟨_,short⟩ (walk h p k i (d i).val j (s.chainValues i))) ver) ∧
      ∀ l < logLifetime, Read h (pathInput p k l
        (fold h p k (sibling s.authenticationPath) l (output h leaf)) (sibling s.authenticationPath l)) ver := by
  intro p k leaf ver
  change Codeword.decode (output h (messageInput p pk.root k m s.randomizer)) = some d at dec
  have msg : simulateQ h (messageDigestWithHash p pk.root k m s.randomizer) =
      output h (messageInput p pk.root k m s.randomizer) := eval_message ..
  let seq := sequenceFin fun i ↦ recoverChainWithHash (m := OracleComp HashSpec) p k i (d i) (s.chainValues i)
  have ends : simulateQ h seq = recovered h p s d := by
    simp only [seq,eval_sequence,recoverChainWithHash,eval_walk]
    rfl
  have ot : simulateQ h (otsLeafWithHash p pk.root k m s.randomizer s.chainValues) = some (output h leaf) := by
    simp only [otsLeafWithHash,simulateQ_bind,Common.bind_id,msg,dec,simulateQ_pure,Common.pure_id]
    change some (simulateQ h (leafHashWithHash p k (simulateQ h seq))) = _
    rw [ends,eval_leaf]
  have in_ots (x : HashInput) (inside : Read h x seq ∨ Read h x (leafHashWithHash p k (recovered h p s d))) : Read h x ver := by
    apply (read_bind ..).2
    left
    apply (read_bind ..).2
    right
    rw [show simulateQ h (messageDigestWithHash pk.parameter pk.root s.leafIndex m s.randomizer) = _ from msg,dec]
    rcases inside with left | right
    · exact (read_bind ..).2 (Or.inl left)
    · apply (read_bind ..).2
      right
      exact (read_bind ..).2 (Or.inl (ends.symm ▸ right))
  constructor
  · exact in_ots _ (Or.inr (read_hash ..))
  constructor
  · intro i j before short
    exact in_ots _ (Or.inl (sequence_read h _ _ i (chain_step_read _ _ _ _ _ _ j _ before short)))
  · intro l before
    apply (read_bind ..).2
    right
    rw [show simulateQ h (otsLeafWithHash pk.parameter pk.root s.leafIndex m s.randomizer s.chainValues) = _ from ot]
    exact (read_bind ..).2 (Or.inl (path_step_read h p k s.authenticationPath logLifetime l _ before))

end LeanXmss.VerifierWitness
end
