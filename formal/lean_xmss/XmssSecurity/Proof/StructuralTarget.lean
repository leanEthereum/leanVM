module

public import XmssSecurity.Proof.CleanWitness
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.VerifierWitness
import all XmssSecurity.Proof.TableWitness
public import XmssSecurity.Proof.CachedDigest
import Common.Codec
import Mathlib.Data.Nat.Bitwise

/-!
# Addressed collision targets

Each physical structural input fixes its chain position, leaf, or Merkle parent.
At a shared ancestor the target depends only on the level and parent index.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation DerivationTable Verification Common OracleComp RandomizerSelection

/-- A Merkle location records the level of its children and the index of the
parent. All indices fit their concrete address fields. -/
inductive StructuralSite where
  | chain (k : LeafIndex) (i : ChainIndex) (step : ChainStep)
  | leaf (k : LeafIndex)
  | node (level : Fin logLifetime) (parent : LeafIndex)

private def fields : StructuralSite → TweakFields
  | .chain k _ s => hashDomainFields (.chain k s)
  | .leaf k => hashDomainFields (.leaf k)
  | .node l j => hashDomainFields (.node (l.val+1) j.val)

/-- All inputs at a structural site carry its header. A chain site also encodes
the chain index in its payload. -/
def AtSite (p : PublicParameter) (site : StructuralSite) (x : HashInput) : Prop :=
  header x = paddedDigest p ++ addressBytes (fields site) ∧
    match site with
    | .chain k i s => ∃ v, x = chainInput p k i s v
    | .leaf _ | .node _ _ => True

private theorem address_parts {f g : TweakFields} (eq : addressBytes f = addressBytes g) :
    f.lo = g.lo ∧ f.hi = g.hi ∧ f.tag = g.tag := by
  simp only [addressBytes, List.append_cancel_right_eq] at eq
  have ls := List.append_inj eq (by simp [littleEndianBytes])
  have head := List.append_inj ls.1 (by simp [littleEndianBytes])
  have lo := congrArg (ofLittleEndianBytes 4) head.1
  have hi := congrArg (ofLittleEndianBytes 3) head.2
  have tag := congrArg (ofLittleEndianBytes 1) ls.2
  simp only [ofLittleEndianBytes_littleEndianBytes] at lo hi tag
  have low (s : BitVec 3) (t : BitVec 5) : (s ++ t).extractLsb' 0 5 = t := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simp
  exact ⟨lo,hi,by simpa only [low] using congrArg (fun b : BitVec 8 ↦ b.extractLsb' 0 5) tag⟩

/-- No input with a structural address shares any signing leaf's message header. -/
theorem atSite_ne_message_header {p : PublicParameter} {s : StructuralSite} {x : HashInput}
    (atAddr : AtSite p s x) (k : LeafIndex) :
    header x ≠ paddedDigest p ++ addressBytes (hashDomainFields (.message k)) := by
  intro same
  have tag := (address_parts (List.append_cancel_left (atAddr.1.symm.trans same))).2.2
  cases s with
  | chain => exact (by decide : (1 : BitVec 5) ≠ 12) tag
  | leaf => exact (by decide : (2 : BitVec 5) ≠ 12) tag
  | node => exact (by decide : (3 : BitVec 5) ≠ 12) tag

/-- Two structural targets named by the same physical hash query have the same
address, including the payload's chain index and the bounded Merkle coordinates. -/
theorem structuralSite_unique {p : PublicParameter} {x : HashInput} {a b : StructuralSite}
    (ha : AtSite p a x) (hb : AtSite p b x) : a = b := by
  obtain ⟨lo,hi,tag⟩ := address_parts (List.append_cancel_left (ha.1.symm.trans hb.1))
  have bounded (k : LeafIndex) : k.val < 2^32 := k.isLt
  have leafEq (k j : LeafIndex) (h : BitVec.ofNat 32 k.val = BitVec.ofNat 32 j.val) : k = j :=
    Fin.ext (by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bounded k),Nat.mod_eq_of_lt (bounded j)] using congrArg BitVec.toNat h)
  have levelEq (k j : Fin logLifetime) (h : BitVec.ofNat 24 (k.val+1) = BitVec.ofNat 24 (j.val+1)) : k = j := by
    have small (x : Fin logLifetime) : x.val+1 < 2^24 := by have := x.isLt; change x.val < 32 at this; omega
    have he := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small k),Nat.mod_eq_of_lt (small j)] at he
    exact Fin.ext (Nat.add_right_cancel he)
  cases a <;> cases b <;> try first
    | exact False.elim ((by decide : (1 : BitVec 5) ≠ 2) tag)
    | exact False.elim ((by decide : (1 : BitVec 5) ≠ 3) tag)
    | exact False.elim ((by decide : (2 : BitVec 5) ≠ 1) tag)
    | exact False.elim ((by decide : (2 : BitVec 5) ≠ 3) tag)
    | exact False.elim ((by decide : (3 : BitVec 5) ≠ 1) tag)
    | exact False.elim ((by decide : (3 : BitVec 5) ≠ 2) tag)
  · obtain ⟨_,ha'⟩ := ha.2
    obtain ⟨_,hb'⟩ := hb.2
    obtain ⟨rfl,rfl,rfl,_⟩ := chainInput_inj p (ha'.symm.trans hb')
    rfl
  · exact congrArg StructuralSite.leaf (leafEq _ _ lo)
  · exact congrArg₂ StructuralSite.node (levelEq _ _ hi) (leafEq _ _ lo)

/-- The sole honest preimage assigned to a site by the fixed table and hash. -/
def honestInput (h : Hash) (v : Values) : StructuralSite → HashInput
  | .chain k i s => chainInput v.parameter k i s (walk h v.parameter k i 0 s.val (v.chain k i))
  | .leaf k => leafInput v.parameter k (fun i ↦ walk h v.parameter k i 0 3 (v.chain k i))
  | .node l j => thInput v.parameter (hashDomainFields (.node (l.val+1) j.val))
      (nodePayload (simulateQ h (hashTree v l.val (2*j.val)))
        (simulateQ h (hashTree v l.val (2*j.val+1))))

/-- The reference input at each site has precisely that site's physical
address, for every backing hash and derivation table. -/
theorem honestInput_atSite (h : Hash) (v : Values) (s : StructuralSite) :
    AtSite v.parameter s (honestInput h v s) := by
  cases s with
  | chain k i t => exact ⟨header_thInput ..,⟨_,rfl⟩⟩
  | leaf k => exact ⟨header_thInput ..,trivial⟩
  | node l j => exact ⟨header_thInput ..,trivial⟩

private def parent (k : LeafIndex) (l : Fin logLifetime) : LeafIndex :=
  ⟨k.val / 2^(l.val+1), lt_of_le_of_lt (Nat.div_le_self ..) k.isLt⟩

/-- Chain and leaf addresses are all reachable. A Merkle address is reachable
when its parent index fits the width of the tree at that level. -/
def ReachableSite : StructuralSite → Prop
  | .chain _ _ _ | .leaf _ => True
  | .node l j => j.val < 2^(logLifetime-(l.val+1))

private theorem parent_reachable (k : LeafIndex) (l : Fin logLifetime) :
    ReachableSite (.node l (parent k l)) := by
  change k.val / 2^(l.val+1) < 2^(logLifetime-(l.val+1))
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add,Nat.sub_add_cancel l.isLt]
  exact k.isLt

private theorem path_target (h : Hash) (v : Values) (k : LeafIndex) (l : Fin logLifetime) :
    pathInput v.parameter k l.val
      (fold h v.parameter k (sibling (authPath h v k)) l.val (output h (honestInput h v (.leaf k))))
      (sibling (authPath h v k) l.val) = honestInput h v (.node l (parent k l)) := by
  have leaf : treeLeaf h v k.val = output h (honestInput h v (.leaf k)) := by
    have hk : indexOf k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [treeLeaf,hk,honestInput]
  have ancestor :=  Correctness.path_root (h := l.val) (k := k.val) (treeLeaf h v) (node h v)
    (sibling (authPath h v k)) (fun j hj ↦ by
      simp only [sibling, lt_trans hj l.isLt, dite_true, authPath, tree_at])
  have partialTree : fold h v.parameter k (sibling (authPath h v k)) l.val
      (output h (honestInput h v (.leaf k))) = simulateQ h (hashTree v l.val (k.val / 2^l.val)) := by
    rw [fold_eq,← leaf,tree_at]
    exact ancestor
  rw [partialTree]
  simp only [pathInput,sibling,l.isLt,dite_true,authPath,honestInput,parent]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_succ,← Nat.div_div_eq_div_mul]
  generalize k.val / 2^l.val = z
  by_cases odd : z % 2 = 1
  · simp only [odd,decide_true,ite_true,Nat.xor_one_of_odd (Nat.odd_iff.mpr odd)]
    rw [show 2*(z/2) = z-1 by omega,show z-1+1 = z by omega]
  · simp only [odd,decide_false,Bool.false_eq_true,ite_false,
      Nat.xor_one_of_even (n := z) (Nat.even_iff.mpr (by omega))]
    rw [show 2*(z/2) = z by omega]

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
      change Read h _ (tweakableHashWithHash p (.chain k ⟨_,short⟩)
        (chainPayload i (simulateQ h (chainWalkWithHash p k i start j v))))
      rw [eval_walk]
      exact read_hash ..

private theorem path_step_read (h : Hash) (p : PublicParameter) (k : LeafIndex) (path : Fin logLifetime → Digest)
    (n l : Nat) (v : Digest) (before : l < n) :
    Read h (pathInput p k l (fold h p k (sibling path) l v) (sibling path l)) (treeFoldWithHash p k path n v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold treeFoldWithHash
    rw [foldPathWith]
    apply (read_bind ..).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
    · exact Or.inl (ih lt)
    · right
      have arg := eval_fold h p k path l v
      unfold treeFoldWithHash at arg
      rw [arg]
      exact read_hash h p (.node (l+1) (k.val/2^(l+1))) _

attribute [local irreducible] Codeword.decode walk fold treeFoldWithHash

private theorem verify_parts (h : Hash) (pk : PublicKeyFields) (m : Message) (s : SignatureFields) (d : Encoding)
    (dec : Codeword.decode (output h (messageInput pk.parameter s.leafIndex m s.randomizer)) = some d) :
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
  change Codeword.decode (output h (messageInput p k m s.randomizer)) = some d at dec
  have msg : simulateQ h (messageDigestWithHash p k m s.randomizer) =
      output h (messageInput p k m s.randomizer) := eval_hash ..
  let seq := sequenceFin fun i ↦ recoverChainWithHash (m := OracleComp HashSpec) p k i (d i) (s.chainValues i)
  have ends : simulateQ h seq = recovered h p s d := by
    simp only [seq,eval_sequence,recoverChainWithHash,eval_walk]
    rfl
  have ot : simulateQ h (otsLeafWithHash p k m s.randomizer s.chainValues) = some (output h leaf) := by
    simp only [otsLeafWithHash,simulateQ_bind,Common.bind_id,msg,dec,simulateQ_pure,Common.pure_id]
    change some (simulateQ h (leafHashWithHash p k (simulateQ h seq))) = _
    rw [ends,eval_leaf]
  have in_ots (x : HashInput) (inside : Read h x seq ∨ Read h x (leafHashWithHash p k (recovered h p s d))) : Read h x ver := by
    apply (read_bind ..).2
    left
    apply (read_bind ..).2
    right
    rw [show simulateQ h (messageDigestWithHash pk.parameter s.leafIndex m s.randomizer) = _ from msg,dec]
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
    rw [show simulateQ h (otsLeafWithHash pk.parameter s.leafIndex m s.randomizer s.chainValues) = _ from ot]
    exact (read_bind ..).2 (Or.inl (path_step_read h p k s.authenticationPath logLifetime l _ before))

/-- Every structural witness compares the attempted input with the honest input
of the single site decoded from that attempt. -/
theorem structuralHit_has_reachable_target (h : Hash) (v : Values) (root : Digest) (m : Message) (sig : SignatureFields) (d : Encoding)
    (dec : Codeword.decode (output h (messageInput v.parameter sig.leafIndex m sig.randomizer)) = some d)
    (hit : StructuralHit h v.parameter sig d (v.chain sig.leafIndex) (authPath h v sig.leafIndex)) :
    ∃ x site, ReachableSite site ∧ AtSite v.parameter site x ∧ Hit h x (honestInput h v site) ∧
      Read h x (verifyWithHash ⟨root,v.parameter⟩ m sig) := by
  obtain ⟨leafRead,chainRead,nodeRead⟩ := verify_parts h ⟨root,v.parameter⟩ m sig d dec
  let k := sig.leafIndex
  rcases hit with ⟨l,b,hit⟩ | hit | ⟨i,j,lt,hit⟩
  · let l' : Fin logLifetime := ⟨l,b⟩
    have target := path_target h v k l'
    let attempt := pathInput v.parameter k l
      (fold h v.parameter k (sibling sig.authenticationPath) l
        (output h (leafInput v.parameter k (recovered h v.parameter sig d))))
      (sibling sig.authenticationPath l)
    exact ⟨attempt,.node l' (parent k l'),parent_reachable k l',⟨header_thInput ..,trivial⟩,
      (congrArg (Hit h attempt) target).mp hit,nodeRead l b⟩
  · exact ⟨_,.leaf k,trivial,⟨header_thInput ..,trivial⟩,hit,leafRead⟩
  · exact ⟨_,.chain k i ⟨_,lt⟩,trivial,⟨header_thInput ..,⟨_,rfl⟩⟩,hit,chainRead i j j.isLt lt⟩

/-- Every structural witness compares the attempted input with the honest input
of the single site decoded from that attempt. -/
theorem structuralHit_has_target (h : Hash) (v : Values) (root : Digest) (m : Message) (sig : SignatureFields) (d : Encoding)
    (dec : Codeword.decode (output h (messageInput v.parameter sig.leafIndex m sig.randomizer)) = some d)
    (hit : StructuralHit h v.parameter sig d (v.chain sig.leafIndex) (authPath h v sig.leafIndex)) :
    ∃ x site, AtSite v.parameter site x ∧ Hit h x (honestInput h v site) ∧
      Read h x (verifyWithHash ⟨root,v.parameter⟩ m sig) := by
  obtain ⟨x,s,_,addr,collides,reads⟩ := structuralHit_has_reachable_target h v root m sig d dec hit
  exact ⟨x,s,addr,collides,reads⟩

/-- A fresh raw answer faces at most one target digest, even if the same
physical input could be submitted while verifying different forged leaves. -/
theorem fresh_structural_rate (p : PublicParameter) (x : HashInput) (target : StructuralSite → Digest) :
    Pr{let w ← $ᵗ HashOutput}[∃ site, AtSite p site x ∧ w.extractLsb' 0 144 = target site] ≤ 1/2^144 := by
  classical
  by_cases present : ∃ site, AtSite p site x
  · obtain ⟨a,ha⟩ := present
    apply (prEvent_mono _ _ (fun w : HashOutput ↦ w.extractLsb' 0 144 = target a) ?_).trans_eq
    · exact truncated_rate _
    · rintro w ⟨b,hb,eq⟩
      exact structuralSite_unique hb ha ▸ eq
  · simp only [show ∀ w : HashOutput, (∃ site, AtSite p site x ∧ w.extractLsb' 0 144 = target site) ↔ False from
      fun _ ↦ ⟨fun ⟨s,hs,_⟩ ↦ present ⟨s,hs⟩, False.elim⟩,prEvent_false,zero_le]

end LeanXmss.VerifierWitness
end
