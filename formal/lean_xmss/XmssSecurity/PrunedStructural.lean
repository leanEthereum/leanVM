module

public import XmssSecurity.PrunedOracle
import XmssSecurity.Proof.VerifierWitness
import XmssSecurity.Proof.PackedStructureReads
import XmssSecurity.Proof.PackedCollisionWitness

/-! # A common collision target for all structural queries under a range key

A site records its addressed chain step, leaf or parent and the corresponding reference digest.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec Common

/-- The tree (including surrogates) and the chain trajectory at every real leaf.
Only depths zero through three are used. -/
structure RangeReference where
  nodes : NodeTable
  chains : LeafIndex → ChainIndex → Nat → Digest

namespace RangeReference

/-- Each addressed output has one target, including at the boundary of the range. -/
@[expose] def digest (ref : RangeReference) : StructuralSite → Digest
  | .chain k i t => ref.chains k i (t.val+1)
  | .leaf k => ref.nodes 0 k.val
  | .node l j => ref.nodes (l.val+1) j.val

/-- All attempts at a surrogate leaf or absent parent are eligible. At real sites the
canonical chain input, leaf payload, or child pair is exempt. -/
@[expose] def eligibleInput (ref : RangeReference) (r : LeafRange) (p : PublicParameter) :
    StructuralSite → HashInput → Prop
  | .chain k i t, x => (r.Contains k) ∧ x ≠ chainInput p k i t (ref.chains k i t.val)
  | .leaf k, x => ¬(r.Contains k) ∨ x ≠ leafInput p k (fun i => ref.chains k i 3)
  | .node l j, x => ¬IsReal r.first r.last (l.val+1) j.val ∨ x ≠ canonical p ref.nodes l.val j.val

/-- A WOTS opening differing at the submitted digits. Any index suffices
when decoding fails or all openings agree. -/
@[expose] noncomputable def selectedChain (ref : RangeReference) (sig : SignatureFields)
    (d : Digest) : ChainIndex :=
  match Codeword.decode d with
  | none => ⟨0,by decide⟩
  | some w => mismatchIndex sig.chainValues (fun i => ref.chains sig.leafIndex i (w i).val)

/-- A differing authentication path yields an eligible structural target for every selected chain.
-/
theorem of_pathHit (ref : RangeReference) (r : LeafRange) (p : PublicParameter)
    (x : HashInput) (w : HashOutput) (i : ChainIndex) (hit : PathHit r p ref.nodes x w) :
    ∃ s, AtSite p s x ∧ (ref.eligibleInput r p s x ∧ XmssSecurity.Bridge.selectedSite i s) ∧
        w.extractLsb' 0 144 = ref.digest s := by
  obtain ⟨s,loc,ok,eq⟩ := hit
  cases s with
  | chain k i t => exact False.elim ok
  | leaf k => exact ⟨_,loc,⟨Or.inl ok,trivial⟩,eq⟩
  | node l j => exact ⟨_,loc,⟨ok,trivial⟩,eq⟩

-- Keep the codeword, walk and tree fold symbolic during the acceptance case split.
set_option backward.isDefEq.respectTransparency false in
/-- Without a structural match on an actual verifier read, an accepted submission must
be in range and use the honest siblings and openings at its decoded depths. -/
theorem accepted_or_match (ref : RangeReference) (r : LeafRange) (p : PublicParameter)
    (h : Hash) (m : Message) (sig : SignatureFields)
    (trajectory : ∀ k, (r.Contains k) → ∀ i n, n ≤ 3 →
      walk h p k i 0 n (ref.chains k i 0) = ref.chains k i n)
    (accept : simulateQ h (verifyWithHash ⟨ref.nodes logLifetime 0,p⟩ m sig) = true) :
    (∃ d, Codeword.decode (output h
        (messageInput p (ref.nodes logLifetime 0) sig.leafIndex m sig.randomizer)) = some d ∧
      (r.Contains sig.leafIndex) ∧
      (∀ l : Fin logLifetime,
          sig.authenticationPath l = ref.nodes l.val (sig.leafIndex.val / 2^l.val ^^^ 1)) ∧
      ∀ i, sig.chainValues i = ref.chains sig.leafIndex i (d i).val) ∨
    ∃ x, Read h x (verifyWithHash ⟨ref.nodes logLifetime 0,p⟩ m sig) ∧
      ∃ s, AtSite p s x ∧ (ref.eligibleInput r p s x ∧ XmssSecurity.Bridge.selectedSite
        (ref.selectedChain sig (output h
            (messageInput p (ref.nodes logLifetime 0) sig.leafIndex m sig.randomizer))) s) ∧
        output h x = ref.digest s := by
  rcases accepted_leaf_or_path_hit r p ref.nodes h m sig accept with ⟨d,dec,leaf,inside,path⟩ | ⟨x,
      read,hit⟩
  · let k := sig.leafIndex
    obtain ⟨leafRead,chainRead,_⟩ := packed_verify_reads h ⟨ref.nodes logLifetime 0,p⟩ m sig d dec
    by_cases same : leafInput p k (recovered h p sig d) = leafInput p k (fun i => ref.chains k i 3)
    · have ends : recovered h p sig d = (fun i => ref.chains k i 3) := leafInput_inj same
      by_cases opens : ∀ i, sig.chainValues i = ref.chains k i (d i).val
      · exact Or.inl ⟨d,dec,inside,path,opens⟩
      · right
        let i := mismatchIndex sig.chainValues (fun i => ref.chains k i (d i).val)
        have different := mismatchIndex_spec _ _ (Classical.not_forall.mp opens)
        obtain ⟨j,lt,ne,coll⟩ := chain_hit_of_mismatch h p k i (d i) _ (ref.chains k i)
          (trajectory k inside i) different (congrFun ends i)
        let t : ChainStep := ⟨_,lt⟩
        have chosen : ref.selectedChain sig (output h
            (messageInput p (ref.nodes logLifetime 0) sig.leafIndex m sig.randomizer)) = i := by
          unfold selectedChain
          rw [dec]
        refine ⟨_,chainRead i j j.isLt lt,.chain k i t,chain_atSite ..,
            ⟨⟨inside,ne⟩,by rw [chosen]; exact rfl⟩,coll.trans ?_⟩
        change output h (chainInput p k i t (ref.chains k i t.val)) = ref.chains k i (t.val+1)
        rw [← trajectory k inside i (t.val+1) (by have b : t.val < 3 := t.isLt; omega),
          walk_succ h p k i 0 t.val _ (by rw [Nat.zero_add]; exact lt),
              trajectory k inside i t.val t.isLt.le]
        simp only [Nat.zero_add]
    · exact Or.inr ⟨_,leafRead,.leaf k,leaf_atSite ..,⟨Or.inr same,trivial⟩,leaf⟩
  · exact Or.inr ⟨x,read,by simpa only [output] using ref.of_pathHit r p x (h x) _ hit⟩

end RangeReference
end LeanXmss.Pruned
end
