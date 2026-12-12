module

public import LeanSphincs.Proof.Transfer.OnPaths
public import LeanSphincs.Model.Correctness
public import LeanSphincs.Proof.Spec.Eager
public import LeanSphincs.Proof.Transfer.Rerun
public import LeanSphincs.Proof.Transfer.StatementGame

@[expose] public section

/-! Two schemes that compute the same values in two encodings, under every fixed permutation, have
the same security and correctness in the model (`Encoding.stronglyUnforgeable`, `Encoding.correct`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

open Transfer

variable {Seed PK SK Req Resp M Sig Seed' PK' SK' Req' Resp' M' Sig' : Type}

/-! ## Under a fixed permutation -/

/-- Coins drawn in the model, under a fixed permutation, are coins. -/
theorem simulateQ_permutationImpl_liftM {α : Type} (σ : Equiv.Perm KeccakState) (p : ProbComp α) :
    simulateQ (permutationImpl σ) (liftM p : OracleComp RandomPermutationOracles α) = p := by
  change simulateQ (permutationImpl σ) (OracleComp.liftComp p RandomPermutationOracles) = p
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change simulateQ (permutationImpl σ) (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) RandomPermutationOracles) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    rfl

/-! ## The reduction's translation of queries -/

/-- An adversary's queries in one encoding as queries in the other: coins and the permutation as they
are, a signing request decoded and its answer encoded. -/
def translate (request : Req' → Req) (response : Resp → Resp') :
    QueryImpl (RandomPermutationOracles + (Req' →ₒ Resp'))
      (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t))
  | .inr m => response <$> liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m)))

theorem translate_ownCalls (request : Req' → Req) (response : Resp → Resp')
    (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) ownCalls
      (ownCalls t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [ownCalls]))

theorem translate_signingRequests (request : Req' → Req) (response : Resp → Resp')
    (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) signingRequests (signingRequests t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [signingRequests]))

/-- Under a fixed permutation, with signers that return the same values in the two encodings, an
event of the signing phase in one encoding implies the corresponding event of the translated
adversary's phase in the other. -/
theorem prEvent_phase_translate_le (σ : Equiv.Perm KeccakState) (request : Req' → Req)
    (response : Resp → Resp') (signOld : Req → OracleComp RandomPermutationOracles Resp)
    (signNew : Req' → OracleComp RandomPermutationOracles Resp') (value : Req → Resp)
    (hOld : ∀ m, simulateQ (permutationImpl σ) (signOld m) = pure (value m))
    (hNew : ∀ m, simulateQ (permutationImpl σ) (signNew m) = pure (response (value (request m))))
    {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req' →ₒ Resp')) α) :
    ∀ (P : α → QueryLog (Req' →ₒ Resp') → Prop) (Q : α → QueryLog (Req →ₒ Resp) → Prop),
      (∀ a (L : List (Req' × Resp)), P a (L.map fun e ↦ ⟨e.1, response e.2⟩) →
        Q a (L.map fun e ↦ ⟨request e.1, e.2⟩)) →
      Pr{let z ← simulateQ (permutationImpl σ) (phase signNew oa)}[P z.1 z.2] ≤
        Pr{let z ← simulateQ (permutationImpl σ)
                (phase signOld (simulateQ (translate request response) oa))}[Q z.1 z.2] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro P Q h
    simp only [simulateQ_pure, phase_pure]
    by_cases hP : P a []
    · have hQ : Q a [] := h a [] hP
      simp [hP, hQ]
    · simp [hP]
  | query_bind t k ih =>
    intro P Q h
    rcases t with t | m
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦
            simulateQ (translate request response) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hR, phase_query_bind_inl, phase_query_bind_inl, simulateQ_bind, simulateQ_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ih u P Q h
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inr m)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m))) >>= fun u ↦
            simulateQ (translate request response) (k (response u)) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        simp [translate]
      rw [hR, phase_query_bind_inr, phase_query_bind_inr, simulateQ_bind, simulateQ_bind, hOld, hNew,
        pure_bind, pure_bind, simulateQ_map, simulateQ_map, prEvent_map, prEvent_map]
      exact ih (response (value (request m)))
        (fun a w ↦ P a ((⟨m, response (value (request m))⟩ : (_ : Req') × Resp') :: w))
        (fun a w ↦ Q a ((⟨request m, value (request m)⟩ : (_ : Req) × Resp) :: w))
        fun a L hP ↦ h a ((m, value (request m)) :: L) hP

/-! ## Two encodings of one scheme -/

/-- `new` is `old` in another encoding: under every fixed permutation the algorithms of both return
values, and those of `new` are the encodings of those of `old`. -/
structure Encoding (old : SignatureScheme Seed PK SK M Sig)
    (new : SignatureScheme Seed' PK' SK' M' Sig') where
  seed : Seed' → Seed
  publicKey : PK → PK'
  request : M' → M
  response : Option Sig → Option Sig'
  forgery : M' × Sig' → M × Sig
  seed_uniform : seed <$> new.sampleSeed =ᵈ old.sampleSeed
  keysOld : Equiv.Perm KeccakState → Seed → PK × SK
  signOld : Equiv.Perm KeccakState → SK → M → Option Sig
  verifyOld : Equiv.Perm KeccakState → PK → M → Sig → Bool
  keysNew : Equiv.Perm KeccakState → Seed' → PK' × SK'
  signNew : Equiv.Perm KeccakState → SK' → M' → Option Sig'
  verifyNew : Equiv.Perm KeccakState → PK' → M' → Sig' → Bool
  keysOld_eq : ∀ σ s, simulateQ (permutationImpl σ) (old.generateKeys s) = pure (keysOld σ s)
  signOld_eq : ∀ σ sk m, simulateQ (permutationImpl σ) (old.sign sk m) = pure (signOld σ sk m)
  verifyOld_eq : ∀ σ pk m signature,
    simulateQ (permutationImpl σ) (old.verify pk m signature) = pure (verifyOld σ pk m signature)
  keysNew_eq : ∀ σ s, simulateQ (permutationImpl σ) (new.generateKeys s) = pure (keysNew σ s)
  signNew_eq : ∀ σ sk m, simulateQ (permutationImpl σ) (new.sign sk m) = pure (signNew σ sk m)
  verifyNew_eq : ∀ σ pk m signature,
    simulateQ (permutationImpl σ) (new.verify pk m signature) = pure (verifyNew σ pk m signature)
  publicKey_eq : ∀ σ s, (keysNew σ s).1 = publicKey (keysOld σ (seed s)).1
  sign_eq : ∀ σ s m,
    signNew σ (keysNew σ s).2 m = response (signOld σ (keysOld σ (seed s)).2 (request m))

variable {old : SignatureScheme Seed PK SK M Sig} {new : SignatureScheme Seed' PK' SK' M' Sig'}

/-- The adversary against `old` that runs an adversary against `new`. -/
def Encoding.adversary (e : Encoding old new)
    (adversary : PK' → OracleComp (RandomPermutationOracles + (M' →ₒ Option Sig')) (M' × Sig'))
    (pk : PK) : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig) :=
  e.forgery <$> simulateQ (translate e.request e.response) (adversary (e.publicKey pk))

/-- Security carries over when a forgery that wins in `new` decodes to one that wins in `old`: it
verifies, and the signer of `old` did not return it. -/
theorem Encoding.stronglyUnforgeable [DecidableEq M] [DecidableEq Sig] [DecidableEq M']
    [DecidableEq Sig'] (e : Encoding old new)
    (hwin : ∀ σ pk (f : M' × Sig') (L : List (M' × Option Sig)),
      e.verifyNew σ (e.publicKey pk) f.1 f.2 = true →
      (¬∃ entry ∈ L.map fun x ↦ (⟨x.1, e.response x.2⟩ : (_ : M') × Option Sig'),
        entry.1 = f.1 ∧ entry.2 = some f.2) →
      e.verifyOld σ pk (e.forgery f).1 (e.forgery f).2 = true ∧
        ¬∃ entry ∈ L.map fun x ↦ (⟨e.request x.1, x.2⟩ : (_ : M) × Option Sig),
          entry.1 = (e.forgery f).1 ∧ entry.2 = some (e.forgery f).2)
    {maxSignings slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths old maxSignings slack securityBits) :
    StronglyUnforgeableOnPaths new maxSignings slack securityBits := by
  intro q adversary hq hn
  refine le_trans ?_ (h q (e.adversary adversary)
    (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_ownCalls e.request e.response) (hq _)))
    (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_signingRequests e.request e.response) (hn _))))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  let N : Seed' → ProbComp Bool := fun s ↦
    (fun z : (M' × Sig') × QueryLog (M' →ₒ Option Sig') ↦
      e.verifyNew σ (e.keysNew σ s).1 z.1.1 z.1.2 &&
        decide (¬∃ entry ∈ z.2, entry.1 = z.1.1 ∧ entry.2 = some z.1.2)) <$>
      simulateQ (permutationImpl σ)
        (phase (new.sign (e.keysNew σ s).2) (adversary (e.keysNew σ s).1))
  let O : Seed → ProbComp Bool := fun s ↦
    (fun z : (M × Sig) × QueryLog (M →ₒ Option Sig) ↦
      e.verifyOld σ (e.keysOld σ s).1 z.1.1 z.1.2 &&
        decide (¬∃ entry ∈ z.2, entry.1 = z.1.1 ∧ entry.2 = some z.1.2)) <$>
      simulateQ (permutationImpl σ)
        (phase (old.sign (e.keysOld σ s).2) (e.adversary adversary (e.keysOld σ s).1))
  have hN : simulateQ (permutationImpl σ) (plainForgeryGame new adversary) = new.sampleSeed >>= N := by
    simp only [plainForgeryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysNew_eq, e.verifyNew_eq, pure_bind, map_pure, bind_pure_comp, N]
  have hO : simulateQ (permutationImpl σ) (plainForgeryGame old (e.adversary adversary)) =
      old.sampleSeed >>= O := by
    simp only [plainForgeryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysOld_eq, e.verifyOld_eq, pure_bind, map_pure, bind_pure_comp, O]
  rw [hN, hO]
  have hstep : ∀ s, Pr{let b ← N s}[b = true] ≤ Pr{let b ← O (e.seed s)}[b = true] := by
    intro s
    simp only [N, O]
    rw [Encoding.adversary, phase_map, simulateQ_map, prEvent_map, prEvent_map, prEvent_map,
      e.publicKey_eq]
    exact prEvent_phase_translate_le σ e.request e.response (old.sign (e.keysOld σ (e.seed s)).2)
      (new.sign (e.keysNew σ s).2) (e.signOld σ (e.keysOld σ (e.seed s)).2)
      (fun m ↦ e.signOld_eq σ _ m) (fun m ↦ by rw [e.signNew_eq, e.sign_eq]) _
      (fun a w ↦ (e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed s)).1) a.1 a.2 &&
        decide (¬∃ entry ∈ w, entry.1 = a.1 ∧ entry.2 = some a.2)) = true)
      (fun a w ↦ (e.verifyOld σ (e.keysOld σ (e.seed s)).1 (e.forgery a).1 (e.forgery a).2 &&
        decide (¬∃ entry ∈ w, entry.1 = (e.forgery a).1 ∧ entry.2 = some (e.forgery a).2)) = true)
      fun a L hP ↦ by
        rw [Bool.and_eq_true, decide_eq_true_eq] at hP ⊢
        exact hwin σ _ a L hP.1 hP.2
  calc Pr{let b ← new.sampleSeed >>= N}[b = true]
      ≤ Pr{let b ← new.sampleSeed >>= fun s ↦ O (e.seed s)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← old.sampleSeed >>= O}[b = true] := by
        rw [← (e.seed_uniform.bind_left _).prEvent_eq, bind_map_left]

/-- Correctness carries over when a signature of `new` is the encoding of a signature of `old`, the
signer of `new` returns nothing only when the signer of `old` does, and the verifier of `new`
accepts a signature when the verifier of `old` accepts the one it encodes. -/
theorem Encoding.correct (e : Encoding old new)
    (hnone : ∀ r : Option Sig, e.response r = none → r = none)
    (hsigned : ∀ σ pk (m : M') (r : Option Sig) (signature' : Sig'),
      e.response r = some signature' →
      ∃ signature, r = some signature ∧
        (e.verifyOld σ pk (e.request m) signature = true →
          e.verifyNew σ (e.publicKey pk) m signature' = true))
    {failure : ℕ → ℝ≥0∞} (h : Correct old failure) : Correct new failure := by
  intro q hq A hA
  refine le_trans ?_ (h q hq ((fun x ↦ (e.seed x.1, e.request x.2)) <$> A) (isWeightBound_map _ hA))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  simp only [correctnessGame, simulateQ_bind, bind_map_left, e.keysOld_eq,
    e.keysNew_eq, e.signOld_eq, e.signNew_eq, pure_bind, e.sign_eq, e.publicKey_eq]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x ↦ ?_
  rcases hc : e.response (e.signOld σ (e.keysOld σ (e.seed x.1)).2 (e.request x.2))
    with _ | signature'
  · simp [hnone _ hc]
  · obtain ⟨signature, hsig, himp⟩ := hsigned σ (e.keysOld σ (e.seed x.1)).1 x.2 _ signature' hc
    simp only [hsig, e.verifyOld_eq, e.verifyNew_eq]
    rcases hv : e.verifyOld σ (e.keysOld σ (e.seed x.1)).1 (e.request x.2) signature with _ | _
    · exact (prEvent_le_one _).trans (by simp)
    · simp [himp hv]

end leanSphincs.Model
