module

public import XmssSecurity.Proof.TableWitness
public import XmssSecurity.Proof.OpeningRead
import XmssSecurity.Proof.HonestWork
import LeanXmss.Code
import LeanXmss.Codec

/-!
# Strong forgery witnesses in the independent-table hash game

A submitted signature at the generated public key gives a structural hash collision, a
matching digest at two distinct message inputs, or an opening below the depth disclosed by
signing. An unanswered or failed signing request discloses no chain position.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig (Message)
open OracleComp VerifierWitness Verification

abbrev SigningLog := Rpm.SufCma.SigningLog SigningRequest (Option Signature)

attribute [local irreducible] Codeword.digestDigits Codeword.decode simulateQ SignatureFields.toSignature Signature.fields referenceRoot

private theorem decoded {x : Digest} {d : Encoding} (eq : Codeword.decode x = some d) :
    Codeword.digestDigits x = d ∧ (∑ i, (d i).val) = targetSum := by
  unfold Codeword.decode at eq
  split at eq
  next valid =>
    cases eq
    exact ⟨rfl, (Common.digitSum_eq_sum _).symm.trans valid⟩
  next => cases eq

private theorem lower_or_equal {x y : Digest} {d e : Encoding} (hd : Codeword.decode x = some d)
    (he : Codeword.decode y = some e) : (∃ i, (d i).val < (e i).val) ∨ (x = y ∧ d = e) := by
  by_cases lower : ∃ i, (d i).val < (e i).val
  · exact Or.inl lower
  · have le (i : ChainIndex) (_ : i ∈ Finset.univ) : (e i).val ≤ (d i).val :=
      Nat.le_of_not_gt fun hh ↦ lower ⟨i,hh⟩
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp ((decoded he).2.trans (decoded hd).2.symm)
    have de : d = e := funext fun i ↦ Fin.ext (eq i (Finset.mem_univ i)).symm
    exact Or.inr ⟨Codeword.eq_of_encoding_eq ((decoded hd).1.trans (de.trans (decoded he).1.symm)),de⟩

private theorem message_input_inj {p : PublicParameter} {k : LeafIndex} {m n : Message} {r t : Randomizer}
    (eq : messageInput p k m r = messageInput p k n t) : m = n ∧ r = t := by
  simp only [messageInput, thInput, List.append_cancel_left_eq] at eq
  have both := List.append_inj eq (by simp)
  have bytes := Vector.toList_inj.mp both.1
  have rho := both.2
  simp only [paddedDigest, List.append_cancel_right_eq] at rho
  refine ⟨by cases m; cases n; congr, ?_⟩
  simpa only [HashSig.ofLittleEndianBytes_littleEndianBytes] using congrArg (HashSig.ofLittleEndianBytes 18) rho

/-- Positions disclosed by a successful request and its actual selected digest. -/
def Disclosed (h : Hash) (p : PublicParameter) (log : SigningLog) (k : LeafIndex) (d : Encoding) : Prop :=
  ∃ req s, (req,some s) ∈ log ∧ req.leafIndex = k ∧
    Codeword.decode (output h (messageInput p k req.message s.fields.randomizer)) = some d

/-- Three witness types, with the attempted inputs computed from the verifier and the
reference values taken from the actual table and signing log. -/
def WinWitness (h : Hash) (v : Values) (log : SigningLog) (f : Forgery) : Prop :=
  let s := f.signature.fields
  let k := s.leafIndex
  let query := messageInput v.parameter k f.message s.randomizer
  ∃ d, Codeword.decode (output h query) = some d ∧
    (StructuralHit h v.parameter s d (v.chain k) (authPath h v k) ∨
     (∃ req signed, (req,some signed) ∈ log ∧ req.leafIndex = k ∧
       Hit h query (messageInput v.parameter k req.message signed.fields.randomizer)) ∨
     ∃ i, ∃ short : (d i).val < 3,
       Read h (chainInput v.parameter k i ⟨_,short⟩ (s.chainValues i))
         (verifyWithHash ⟨referenceRoot h v.parameter k (v.chain k) (authPath h v k),v.parameter⟩ f.message s) ∧
       s.chainValues i = walk h v.parameter k i 0 (d i).val (v.chain k i) ∧
       ∀ e, Disclosed h v.parameter log k e → (d i).val < (e i).val)

/-- A winning verification under the generated key has one of the three witnesses. The log
contains all requests, including failures, with replies evaluated using the same hash. -/
theorem win_witness (h : Hash) (v : Values) (log : SigningLog) (f : Forgery)
    (replies : ∀ z ∈ log, simulateQ h ((hashScheme v).sign () z.1) = z.2)
    (won : RandomPermutationModel.sufCmaScheme.winningCondition log f = true)
    (accepted : simulateQ h ((hashScheme v).verify (simulateQ h ((hashScheme v).keygen ())).1 f) = true) :
    WinWitness h v log f := by
  let s := f.signature.fields
  let k := s.leafIndex
  have good : SigningTranscript.NoLeafIndexReused log ∧
      ¬ Rpm.SufCma.SignerReturnedForgery SigningRequest.message log f.message f.signature := of_decide_eq_true won
  rw [keygen_reference h v k, hashScheme_verify, PublicKeyFields.toPublicKey_fields] at accepted
  obtain ⟨d,dec,hit | ⟨path,values⟩⟩ := classify_openings h v.parameter f.message s (v.chain k) (authPath h v k) accepted
  · exact ⟨d,dec,Or.inl hit⟩
  refine ⟨d,dec,Or.inr ?_⟩
  let pk : PublicKeyFields := ⟨referenceRoot h v.parameter k (v.chain k) (authPath h v k),v.parameter⟩
  have read (i : ChainIndex) (short : (d i).val < 3) :=
    verifier_reads_opening h pk f.message s d dec i short
  by_cases existsReply : ∃ req signed, (req,some signed) ∈ log ∧ req.leafIndex = k
  · obtain ⟨req, sig, mem, same⟩ := existsReply
    obtain ⟨rho,e,orig,wire⟩ := signed_openings h v req sig (replies _ mem)
    rw [same] at orig wire
    have rd : sig.fields.randomizer = rho := by rw [wire, SignatureFields.toSignature_fields]
    rcases lower_or_equal dec orig with ⟨i,low⟩ | ⟨digest,digits⟩
    · have short : (d i).val < 3 := by have b : (e i).val < 4 := (e i).isLt; omega
      refine Or.inr ⟨i,short,read i short,values i,?_⟩
      rintro other ⟨r,t,hm,leaf,decoded'⟩
      have unique := List.inj_on_of_nodup_map good.1 mem hm (same.trans leaf.symm)
      cases unique
      rw [rd,orig] at decoded'
      exact Option.some.inj decoded' ▸ low
    · refine Or.inl ⟨req,sig,mem,same,?_,by rwa [rd]⟩
      intro eq
      rw [rd] at eq
      obtain ⟨msg,random⟩ := message_input_inj eq
      apply good.2
      refine ⟨(req,some sig),mem,msg.symm,?_⟩
      apply congrArg some
      refine wire.trans (Eq.trans (congrArg SignatureFields.toSignature ?_) f.signature.fields_toSignature)
      rw [← digits, ← random, ← funext values, ← path]
  · obtain ⟨i,lt⟩ : ∃ i, (d i).val < 3 := by
      by_contra no
      have zero (i : ChainIndex) : 3-(d i).val = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt (fun e : (d i).val < 3 ↦ no ⟨i,e⟩))
      have total := HonestWork.verificationChainSteps _ d dec
      simp only [zero, Finset.sum_const_zero] at total
      exact (by decide : (0:Nat) ≠ 69) total
    exact Or.inr ⟨i, lt, read i lt, values i, fun _ ⟨r,t,mem,eq,_⟩ ↦ (existsReply ⟨r,t,mem,eq⟩).elim⟩

end LeanXmss.DerivationTable
end
