module

public import XmssSecurity.Proof.PackedClient
public import XmssSecurity.Proof.PackedVerifierCost
public import XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.SigningFailure.Digits
import all XmssSecurity.Proof.PackedSelection
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.PackedDigest

/-!
# Classifying an accepted packed forgery on a signed transcript

With the installed chain table fixed, the verifier can acquire an honest opening
below the disclosed depth only by guessing it. Otherwise, changing a signature
requires a structural collision or a second input for a digest selected at its leaf.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Common LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
set_option backward.isDefEq.respectTransparency false

private theorem decoded {x : Digest} {d : Encoding} (hd : LeanXmss.Codeword.decode x = some d) :
    HashSig.digestDigits x = d ∧ (∑ i, (d i).val) = 147 := by
  unfold LeanXmss.Codeword.decode at hd
  split at hd
  next valid =>
    cases hd
    exact ⟨rfl,(Common.digitSum_eq_sum _).symm.trans valid⟩
  next => cases hd

private theorem lower_or_equal {x y : Digest} {d e : Encoding}
    (hd : LeanXmss.Codeword.decode x = some d) (he : LeanXmss.Codeword.decode y = some e) :
    (∃ i, (d i).val < (e i).val) ∨ (x = y ∧ d = e) := by
  by_cases lower : ∃ i, (d i).val < (e i).val
  · exact Or.inl lower
  · have le (i : ChainIndex) (_ : i ∈ Finset.univ) : (e i).val ≤ (d i).val :=
      Nat.le_of_not_gt fun hh => lower ⟨i,hh⟩
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp ((decoded he).2.trans (decoded hd).2.symm)
    have de : d = e := funext fun i => Fin.ext (eq i (Finset.mem_univ i)).symm
    exact Or.inr ⟨LeanXmss.Codeword.digits_injective ((decoded hd).1.trans (de.trans (decoded he).1.symm)),de⟩

private theorem walk_table (h : Hash) (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (d : Digit) :
    walk (h.compose (installed p u ends high)) p k i 0 d.val (u (k,i,⟨0,by decide⟩)) = opening u ends k i d := by
  rw [← eval_walk, QueryImpl.simulateQ_compose, chain_opening, simulateQ_pure]
  rfl

/-- The depth at a submitted leaf is below or equal to every successful opening so far.
A position strictly below all those openings has never been disclosed. -/
def PackedDepths (h : Hash) (p root : PublicParameter) (log : PackedLog) (depth : Depths) : Prop :=
  ∀ a : Position, (∀ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log →
    r.leafIndex = a.1 → ∀ d : Encoding, LeanXmss.Codeword.decode
      (output h (messageInput p root a.1 r.message s.randomness)) = some d →
    a.2.2.val < (d a.2.1).val) → a.2.2.val < (depth a.1 a.2.1).val

/-- The signed digest determines every returned chain value and the path at its leaf. -/
def PackedReplies (h : Hash) (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (path : LeafIndex → MerkleLevel → Digest) (log : PackedLog) : Prop :=
  ∀ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log →
    ∃ d : Encoding, LeanXmss.Codeword.decode (output h (messageInput p root r.leafIndex r.message s.randomness)) = some d ∧
      s.chainValue = (fun i => opening u ends r.leafIndex i (d i)) ∧ s.authPath = path r.leafIndex

attribute [local irreducible] simulateQ referenceRoot LeanXmss.Codeword.decode

/-- For a verifier that never touches an undisclosed input, a genuine forgery either
collides at an addressed chain, leaf or parent or matches a selected message digest at
its own signing leaf. Failed requests remain in the log used for the no-reuse check. -/
theorem packed_clean_witness (back : Hash) (p root : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (path : LeafIndex → MerkleLevel → Digest)
    (f : Forgery) (log : PackedLog) (depth : Depths) :
    let h := back.compose (installed p u ends high)
    let k := f.leafIndex
    let sig := toRealSig k f.signature
    let pk : LeanXmss.PublicKeyFields := ⟨root,p⟩
    let starts := fun i => u (k,i,⟨0,by decide⟩)
    referenceRoot h p k starts (path k) = root →
    PackedReplies h p root u ends path log → PackedDepths h p root log depth →
    SigningTranscript.Valid log → ¬SigningTranscript.Contains log f →
    simulateQ h (LeanXmss.Verification.verifyWithHash pk f.message sig) = true →
    (∀ x, Read h x (LeanXmss.Verification.verifyWithHash pk f.message sig) → contactAt p u depth x = false) →
    ∃ d : Encoding, LeanXmss.Codeword.decode (output h (messageInput p root k f.message sig.randomizer)) = some d ∧
      (StructuralHit h p sig d starts (path k) ∨
       ∃ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log ∧ r.leafIndex = k ∧
         Hit h (messageInput p root k f.message sig.randomizer) (messageInput p root k r.message s.randomness)) := by
  intro h k sig pk starts root_eq replies depths valid fresh accepted clean
  have test : simulateQ h (LeanXmss.Verification.verifyWithHash
      ⟨referenceRoot h p k starts (path k),p⟩ f.message sig) = true := by rwa [root_eq]
  obtain ⟨d,dec,structural | ⟨hp,values⟩⟩ := classify_openings h p f.message sig starts (path k) test
  · change LeanXmss.Codeword.decode (output h (messageInput p (referenceRoot h p k starts (path k)) k
        f.message sig.randomizer)) = some d at dec
    rw [root_eq] at dec
    exact ⟨d,dec,Or.inl structural⟩
  change LeanXmss.Codeword.decode (output h (messageInput p (referenceRoot h p k starts (path k)) k
    f.message sig.randomizer)) = some d at dec
  rw [root_eq] at dec
  refine ⟨d,dec,Or.inr ?_⟩
  have exposed (i : ChainIndex) (short : (d i).val < 3) : ¬ (d i).val < (depth k i).val := by
    intro below
    let a : Position := (k,i,⟨(d i).val,short⟩)
    have actual : sig.chainValues i = u a := (values i).trans
      ((walk_table back p u ends high k i (d i)).trans (by simp [opening,short,a]))
    have off := clean _ (verifier_reads_opening h pk f.message sig d dec i short)
    change contactAt p u depth (chainInput p a.1 a.2.1 a.2.2 (sig.chainValues i)) = false at off
    unfold contactAt at off
    rw [(decodeProbe_eq_some p _ a (sig.chainValues i)).2 rfl] at off
    simp [a,below,actual] at off
  by_cases found : ∃ r s, (⟨r,some s⟩ : (t : SignRequest) × SigningSpec.Range t) ∈ log ∧ r.leafIndex = k
  · obtain ⟨r,s,mem,leaf⟩ := found
    obtain ⟨e,sel,opens,sibs⟩ := replies r s mem
    rw [leaf] at sel opens sibs
    rcases lower_or_equal dec sel with ⟨i,low⟩ | ⟨digest,eq⟩
    · have short : (d i).val < 3 := by have b : (e i).val < 4 := (e i).isLt; omega
      exfalso
      apply exposed i short
      apply depths (k,i,⟨(d i).val,short⟩)
      intro t other hm atLeaf w hw
      have same := List.inj_on_of_nodup_map valid mem hm (leaf.trans atLeaf.symm)
      cases same
      exact Option.some.inj (sel.symm.trans hw) ▸ low
    · refine ⟨r,s,mem,leaf,?_,digest⟩
      intro same
      simp only [messageInput, message_input] at same
      have fields := (Concrete.encodingHashInput_inj (parameter := p) (root := root) (leafIndex := k)
        (message := f.message) (randomness := sig.randomizer) (parameter' := p) (root' := root)
        (leafIndex' := k) (message' := r.message) (randomness' := s.randomness) same).2.2.2
      apply fresh
      refine ⟨⟨r,some s⟩,mem,?_,?_⟩
      · cases r
        exact congrArg₂ SignRequest.mk leaf fields.1.symm
      · apply congrArg some
        have chain : f.signature.chainValue = fun i => opening u ends k i (d i) :=
          funext fun i => (values i).trans (walk_table back p u ends high k i (d i))
        have hr : f.signature.randomness = s.randomness := fields.2
        have ha : f.signature.authPath = path k := hp
        cases s
        cases f with
        | mk key m sig =>
          cases sig
          subst e
          congr <;> first | exact hr.symm | exact opens.trans chain.symm | exact sibs.trans ha.symm
  · obtain ⟨i,short⟩ : ∃ i, (d i).val < 3 := by
      by_contra! ge
      have z (i : ChainIndex) : 3 - (d i).val = 0 := Nat.sub_eq_zero_of_le (ge i)
      have steps := LeanXmss.Verification.verificationChainSteps _ _ dec
      simp only [z,Finset.sum_const_zero] at steps
      contradiction
    exfalso
    exact exposed i short (depths (k,i,⟨_,short⟩) fun r s hm hk => (found ⟨r,s,hm,hk⟩).elim)

end XmssSecurity.Bridge
end
