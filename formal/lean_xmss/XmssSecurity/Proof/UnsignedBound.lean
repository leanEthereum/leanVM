module

public import XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.VerifiedQueries
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.TableHashGame
import XmssSecurity.Proof.TableHashBound
import Common.SufCmaRpm

/-!
# Forgery probability before any signature is requested

Without a signing request, a surviving observation has an empty signing log.
Only the hidden-chain and structural terms remain in the real byte-level game.
-/

public section
namespace LeanXmss.DerivationTable
open HashSig OracleComp OracleSpec Common Common.SufCma ProgrammedChains VerifierWitness

private theorem no_request_log {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (x : OracleComp (World + (SigningRequest →ₒ Option Signature)) α) (st : DisclosureState)
    (budget : QueryCostAtMost x requestCalls 0) (c final : HashSpec.QueryCache) (a : α) (s : DisclosureState)
    (run : (some (a,s),final) ∈ support ((simulateQ HashSpec.romImpl (installedUntilWith none p u ends high
      bases true x st (fun val state ↦ pure (some (val,state))))).run c)) : s.log = st.log := by
  induction x using OracleComp.inductionOn generalizing st c with
  | pure v =>
    change (some (a,s),final) ∈ support ((simulateQ HashSpec.romImpl (pure (some (v,st)) : OracleComp World _)).run c) at run
    have eq : (some (a,s),final) = (some (v,st),c) := by simpa only [installedUntilWith,simulateQ_pure,
      StateT.run_pure,support_pure,Set.mem_singleton_iff] using run
    exact congrArg DisclosureState.log (congrArg Prod.snd (Option.some.inj (congrArg Prod.fst eq)))
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    let cont := fun v ↦ installedUntilWith none p u ends high bases true (k v) st (fun t state ↦ pure (some (t,state)))
    rcases t with (coin | key) | req
    · change (some (a,s),final) ∈ support ((simulateQ HashSpec.romImpl
        ((liftM (World.query (.inl coin)) : OracleComp World _) >>= cont)).run c) at run
      rw [simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
      obtain ⟨mid,_,rest⟩ := run
      exact ih mid.1 st (tail mid.1) mid.2 rest
    · change (some (a,s),final) ∈ support ((simulateQ HashSpec.romImpl (if _ then pure none else _)).run c) at run
      split at run
      · simp at run
      · rw [simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
        obtain ⟨mid,_,rest⟩ := run
        exact ih mid.1 st (tail mid.1) mid.2 rest
    · exact (Nat.not_succ_le_zero 0 enough).elim

private theorem submit_no_requests (a : HashAdversary) (pk : PublicKey) (budget : QueryCostAtMost (a pk) requestCalls 0) :
    QueryCostAtMost (submitAndVerify a pk) requestCalls 0 := by
  unfold submitAndVerify
  apply budget.bind (b := 0)
  intro f
  rw [bind_pure_comp]
  apply isWeightBound_map
  apply isWeightBound_simulateQ forwardHash (fun _ ↦ 0)
  · exact fun t ↦ isWeightBound_query (spec := World + (SigningRequest →ₒ Option Signature)) requestCalls (.inl (.inr t))
  · exact QueryCostAtMost.zero_weight _

/-- The signed-partner probability is zero for every adversary with no signing
requests, including one that makes its hash queries adaptively. -/
theorem averageSignedPartner_zero (a : HashAdversary) (unsigned : ∀ pk, QueryCostAtMost (a pk) requestCalls 0) :
    averageSignedPartner a = 0 := by
  have fixed (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
      (bases : LeafIndex → Message → Randomizer) : signedPartnerPr p ends high bases a = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    rintro ⟨u,obs,final⟩ reached ⟨f,ok,st,eq,_,req,s,member⟩
    rw [mem_support_bind_iff] at reached
    obtain ⟨u',_,reached⟩ := reached
    rw [support_map] at reached
    obtain ⟨pair,h,e⟩ := reached
    cases e
    change obs = some ((f,ok),st) at eq
    rw [eq] at h
    rw [observeClean,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at h
    obtain ⟨⟨root,c⟩,_,run⟩ := h
    have empty := no_request_log _ _ _ _ _ _ _ (submit_no_requests a _ (unsigned _)) c _ _ st run
    change st.log = [] at empty
    simp [empty] at member
  simp only [averageSignedPartner,fixed,ENNReal.toReal_zero,Finset.expect_const_zero]

/-- An unconditional real-permutation bound for adversaries that have seen
the public key and make no signing requests. -/
theorem forgery_probability_le_unsigned (a : MasterSeed.Adversary) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (unsigned : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost 0) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat)+87)/2^143 + q/2^254 := by
  have costs := hashAdversary_cost a q 0 direct unsigned
  have cap (pk) : (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost lifetime := by
    have h := unsigned pk
    rw [Rpm.SufCma.signingRequestCost_eq, Rpm.SufCma.queryCostAtMost_adversary_iff] at h ⊢
    exact h.mono (Nat.zero_le _)
  apply le_trans (forgery_probability_le_of_meanHashWin a q 86 direct cap ?_) (le_of_eq (by push_cast; ring))
  intro _
  have hidden := averageRomWin_le_masked_clean (hashAdversary a) q (fun pk ↦ (costs pk).1)
  have struct := averageCleanWitness_le_signed (hashAdversary a) q (fun pk ↦
    ((costs pk).1).mono_weight (by
      rintro ((n | x) | req)
      · exact le_rfl
      · exact Verification.verifierFee_le _ _ _ _ 1 (by decide) le_rfl
      · exact le_rfl))
  rw [averageSignedPartner_zero _ (fun pk ↦ (costs pk).2),zero_add] at struct
  change averageRomWin (hashAdversary a) ≤ _
  have witnesses := averageMaskedCleanWin_le_cleanWitness (hashAdversary a)
  linarith only [hidden,witnesses,struct]

end LeanXmss.DerivationTable
end
