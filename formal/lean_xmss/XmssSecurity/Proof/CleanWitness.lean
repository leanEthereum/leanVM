module

public import XmssSecurity.Proof.FirstChainContact
public import XmssSecurity.Proof.WinWitness
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.WinWitness
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.ProgrammedChains
import LeanXmss.Codec

/-!
# Witnesses at the contact-free verifier

The completed backing oracle and the installed predecessors together determine the
hash function used for replay. The disclosure threshold records the least digit
at each chain among successful responses in the log.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness DerivationTable OracleComp OracleSpec

/-- Below the current threshold are precisely the predecessors below every logged
opening at their leaf. Failed signing requests contribute no openings. -/
def DepthsAgree (h : Hash) (p : PublicParameter) (log : SigningLog) (depth : Depths) : Prop :=
  ∀ a : Position, a.2.2.val < (depth a.1 a.2.1).val ↔
    ∀ e, Disclosed h p log a.1 e → a.2.2.val < (e a.2.1).val

theorem depthsAgree_nil (h : Hash) (p : PublicParameter) : DepthsAgree h p [] initialDepths := by
  intro a
  simp [Disclosed, initialDepths]
  exact a.2.2.isLt

theorem depthsAgree_none {h : Hash} {p : PublicParameter} {log : SigningLog} {depth : Depths}
    (old : DepthsAgree h p log depth) (req : SigningRequest) :
    DepthsAgree h p (log ++ [(req,none)]) depth := by
  intro a
  simpa [Disclosed] using old a

theorem depthsAgree_some {h : Hash} {p : PublicParameter} {log : SigningLog} {depth : Depths}
    (old : DepthsAgree h p log depth) (req : SigningRequest) (s : Signature) (digits : Encoding)
    (dec : Codeword.decode (output h (messageInput p req.leafIndex req.message s.fields.randomizer)) = some digits) :
    DepthsAgree h p (log ++ [(req,some s)]) (disclose depth req.leafIndex digits) := by
  intro a
  rw [hidden_after_disclose, old a]
  constructor
  · rintro ⟨earlier, latest⟩ e ⟨r,t,mem,leaf,de⟩
    rcases List.mem_append.mp mem with hm | hm
    · exact earlier e ⟨r,t,hm,leaf,de⟩
    · obtain ⟨rfl, rfl⟩ := (show r = req ∧ t = s by simpa using List.mem_singleton.mp hm)
      rw [← leaf, dec] at de
      exact Option.some.inj de ▸ latest leaf.symm
  · intro below
    refine ⟨fun e ⟨r,t,hm,leaf,de⟩ ↦ below e ⟨r,t,List.mem_append_left _ hm,leaf,de⟩,?_⟩
    intro same
    exact below digits ⟨req,s,List.mem_append_right _ (List.mem_singleton_self _),same.symm, same.symm ▸ dec⟩

/-- With the backing replies fixed, the installed hash evaluates each honest
chain to its sampled predecessor or endpoint at the chosen digit. -/
theorem walk_installed (h : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (d : Fin 4) :
    walk (h.compose (installed p u ends high)) p k i 0 d.val (u (k,i,⟨0,by decide⟩)) = opening u ends k i d := by
  rw [← eval_walk, QueryImpl.simulateQ_compose, chain_opening, simulateQ_pure]
  rfl

/-- A structural collision or a distinct message input that hashes to a signed
digest at the forged leaf, evaluated against one full installed hash function. -/
def CleanWitness (h : Hash) (v : Values) (log : SigningLog) (f : Forgery) : Prop :=
  let s := f.signature.fields
  let k := s.leafIndex
  let query := messageInput v.parameter k f.message s.randomizer
  ∃ d, Codeword.decode (output h query) = some d ∧
    (StructuralHit h v.parameter s d (v.chain k) (authPath h v k) ∨
     ∃ req signed, (req,some signed) ∈ log ∧ req.leafIndex = k ∧
       Hit h query (messageInput v.parameter k req.message signed.fields.randomizer))

/-- In a verifier transcript containing no physical hidden read, the ordinary
forgery witness reduces to a structural collision or a same-leaf digest match. -/
theorem clean_witness (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (log : SigningLog) (depth : Depths) (f : Forgery) :
    let h := back.compose (installed p u ends high)
    let v := derivations p u bases
    let k := f.signature.fields.leafIndex
    let pk : PublicKeyFields := ⟨referenceRoot h p k (v.chain k) (authPath h v k),p⟩
    DepthsAgree h p log depth →
    (∀ x, Read h x (verifyWithHash pk f.message f.signature.fields) → contactAt p u depth x = false) →
    WinWitness h v log f → CleanWitness h v log f := by
  intro h v k pk depths clean witness
  obtain ⟨d,dec,structural | digest | ⟨i,short,read,auth,below⟩⟩ := witness
  · exact ⟨d,dec,Or.inl structural⟩
  · exact ⟨d,dec,Or.inr digest⟩
  · let a : Position := (k,i,⟨(d i).val,short⟩)
    have hidden := (depths a).2 below
    have eq : f.signature.fields.chainValues i = u a := by
      rw [auth]
      exact (walk_installed back p u ends high k i (d i)).trans (by simp [opening, short, a])
    have lookup := (decodeProbe_eq_some p _ a (f.signature.fields.chainValues i)).2 rfl
    have no := clean _ read
    change contactAt p u depth (chainInput p a.1 a.2.1 a.2.2 (f.signature.fields.chainValues i)) = false at no
    unfold contactAt at no
    rw [lookup] at no
    simp [hidden,eq] at no

end LeanXmss.ProgrammedChains
end
