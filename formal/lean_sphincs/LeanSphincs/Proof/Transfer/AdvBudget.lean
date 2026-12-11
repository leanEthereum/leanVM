module

public import LeanSphincs.Proof.Transfer.OnPaths
public import LeanSphincs.Proof.Transfer.TwoHashes
public import LeanSphincs.Proof.Transfer.PiOnly
public import LeanSphincs.Proof.Transfer.Linear

section

@[expose] public section

/-!
# The game with a winning condition is the two-hash form, the hashes over `π`

A two-hash scheme with its hashes over `π` is a scheme of the game with a winning condition
(`Proof/Transfer/WithWin.lean`).
-/

open OracleComp OracleSpec

namespace leanSphincs.Transfer

open Model

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

theorem forgeryGameWithWin_overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGameWithWin (S.overPermutation e₁ len rd) main = forgeryGameWithHash e₁ len rd S main := rfl

/-- The permutation calls of a hash query over `π`, SHAKE256 being read to `len k` bytes. -/
def hashPermutationCost (len : K → ℕ) : List UInt8 ⊕ (List UInt8 × K) → ℕ
  | .inl m => m.length / 136 + 1
  | .inr (m, k) => m.length / 136 + 1 + (len k - 1) / 136

theorem twoHashOverPermutation_cost (t : List UInt8 ⊕ (List UInt8 × K)) :
    QueryCostAtMost (twoHashOverPermutation e₁ len rd t) permutationCallCost
      (hashPermutationCost len t) := by
  rcases t with m | ⟨m, k⟩
  · exact isWeightBound_map _ (isWeightBound_map _ (keccak256With_cost m))
  · exact isWeightBound_map _ (shake256With_cost m (len k))

theorem simulateQ_twoHashOverPermutation_cost {β : Type} {X : OracleComp (TwoHashSpec R₁ R₂ K) β}
    {Q : ℕ} (h : QueryCostAtMost X (hashPermutationCost len) Q) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation e₁ len rd) X) permutationCallCost Q :=
  isWeightBound_simulateQ _ _ _ (twoHashOverPermutation_cost e₁ len rd) h

end leanSphincs.Transfer

end

end

section

@[expose] public section

/-!
# SUF-CMA security at the adversary's own count, with two hash functions

A random-oracle bound at the adversary's own count (`RomBoundOwn`, or `RomBoundAdv` without the bound
on the experiment's count) gives `StronglyUnforgeableWithWin`.
-/

open OracleComp OracleSpec MeasureTheory
open leanSphincs.Lanes
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

section Weight

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'} {α : Type}

theorem isWeightBound_run_simulateQ_writer {L : Type} [EmptyCollection L] [Append L]
    [LawfulAppend L] (impl : QueryImpl spec (WriterT L (OracleComp spec'))) (w : ι → ℕ)
    (w' : ι' → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t).run w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (simulateQ impl oa).run w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind']
    exact ((hstep t).bind fun z ↦ isWeightBound_map _ (ih z.1 (h.2 z.1))).mono (by omega)

end Weight

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₁] [SampleableType R₂]

/-! ## The bound at the adversary's own count, in the random-oracle model -/

def advHashCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

def requestCalls : (ℕ ⊕ (List UInt8 ⊕ List UInt8)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A random-oracle bound at the adversary's own count: every adversary that itself makes at most
`q` hash calls and `maxRequests` signing requests wins with probability at most
`(q + slack) / 2^bits`. -/
def RomBoundAdv (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (bits slack maxRequests : ℕ) : Prop :=
  ∀ q (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
    (∀ pk, QueryCostAtMost (main pk) requestCalls maxRequests) →
      Pr{let r ← romExperiment cut S main}[r.1 = true] ≤
        ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞)

/-- `RomBoundAdv` for the adversaries whose experiment makes at most `q + honest` hash calls in all, the
honest parties' included. -/
def RomBoundOwn (cut : K → R₂ → R₂) (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (bits slack maxRequests honest : ℕ) : Prop :=
  ∀ q (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
    (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
    (∀ pk, QueryCostAtMost (main pk) requestCalls maxRequests) →
    (∀ r ∈ support (romExperiment cut S main), r.2 ≤ q + honest) →
      Pr{let r ← romExperiment cut S main}[r.1 = true] ≤
        ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞)

/-! ## The adversary's calls through its readings -/

def advCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl t => permCallsH t
  | .inr _ => 0

def requestCallsH : KSpecH.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

def advCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl t => permCallsB t
  | .inr _ => 0

def requestCallsB : KSpecB.Domain ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

def advCallsM : (ℕ ⊕ ((List UInt8 ⊕ (List UInt8 × K)) ⊕ XofInput)) ⊕ Req → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

def requestCallsM : (ℕ ⊕ ((List UInt8 ⊕ (List UInt8 × K)) ⊕ XofInput)) ⊕ Req → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem embedS_advCalls (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) advCallsH (ownCalls t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by
      simp [advCallsH, permCallsH, ownCalls, permutationCallCost])

theorem embedS_requests (t : RandomPermutationOracles.Domain ⊕ Req) :
    QueryCostAtMost (embedS (Resp := Resp) t) requestCallsH (signingRequests t) := by
  rcases t with (n | q) | r <;> simp only [embedS, embed, simulateQ_spec_query] <;>
    exact (isWeightBound_query _ _).mono (by simp [requestCallsH, signingRequests])

theorem relabelS_advCalls (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) advCallsB (advCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, permCallsB, advCallsH, permCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, permCallsB, advCallsH, permCallsH]))
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [advCallsB, permCallsB, advCallsH, permCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsB, advCallsH])

theorem relabelS_requests (t : KSpecH.Domain ⊕ Req) :
    QueryCostAtMost (relabelS (Resp := Resp) t) requestCallsB (requestCallsH t) := by
  rcases t with (n | m | q) | r
  · simp only [relabelS, relabel, simulateQ_spec_query]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS, relabel, simulateQ_map, simulateQ_spec_query]
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsB, requestCallsH]))
  · simp only [relabelS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsB, requestCallsH])

variable (e₁ : DigestBytes ≃ R₁) {nb n₂ : ℕ} (R : XofReading R₂ K 136 nb n₂)

theorem ofKS_advCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t) (advCallsM (K := K))
      (romCalls t) := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, romCalls])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [advCallsM, romCalls])

theorem ofKS_requestCallsM (t : KRom.Domain) :
    QueryCostAtMost (ofKS (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t) requestCallsM 0 := by
  rcases t with n | m
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])
  · simp only [ofKS]
    exact (isWeightBound_query _ _).mono (by simp [requestCallsM])

theorem simAdvM_advCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState RateBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t).run s)
      advCallsM (advCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ _ _ ofKS_advCallsM (isWeightBound_idealImpl t s)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advCallsM, advCallsB]))

theorem simAdvM_requestCallsM (t : KSpecB.Domain ⊕ Req) (s : SimState RateBytes KRest KCap) :
    QueryCostAtMost ((simAdvM (R₁ := R₁) (R₂ := R₂) (K := K) (Req := Req) (Resp := Resp) t).run s)
      requestCallsM (requestCallsB t) := by
  rcases t with t | r
  · exact isWeightBound_simulateQ _ (fun _ ↦ 0) _ ofKS_requestCallsM
      (Common.QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, s)) <$>
      (liftM ((Mixed R₁ R₂ K + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCallsM, requestCallsB]))

theorem toNS_advHashCalls (t : (Mixed R₁ R₂ K).Domain ⊕ Req)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ R t).run c) advHashCalls
      (advCallsM t) := by
  rcases t with t | r
  · have ht := isWeightBound_mixedToNarrow (wideSplit e₁) R t c
    rw [narrowCalls_eq] at ht
    show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ R t).run c)) advHashCalls (advCallsM (.inl t))
    refine isWeightBound_simulateQ _ hashCalls advHashCalls
      (fun u ↦ (isWeightBound_query advHashCalls (.inl u)).mono (by
        rcases u with n | m <;> simp [advHashCalls, hashCalls])) (ht.mono ?_)
    rcases t with n | m <;> simp [advCallsM, mixedCalls]
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [advHashCalls, advCallsM]))

theorem toNS_requestCalls (t : (Mixed R₁ R₂ K).Domain ⊕ Req)
    (c : Priv (List UInt8) (List UInt8) ExtBytes 136 nb n₂) :
    QueryCostAtMost ((toNS (Req := Req) (Resp := Resp) e₁ R t).run c) requestCalls
      (requestCallsM t) := by
  rcases t with t | r
  · show QueryCostAtMost (simulateQ (fun u ↦
        liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inl u)) :
        QueryImpl (World R₁ R₂) (OracleComp (World R₁ R₂ + (Req →ₒ Resp))))
          ((toN e₁ R t).run c)) requestCalls 0
    exact isWeightBound_simulateQ _ (fun _ ↦ 0) requestCalls
      (fun u ↦ (isWeightBound_query requestCalls (.inl u)).mono (by simp [requestCalls]))
      (Common.QueryCostAtMost.zero_weight _)
  · show QueryCostAtMost ((fun a ↦ (a, c)) <$>
      (liftM ((World R₁ R₂ + (Req →ₒ Resp)).query (.inr r)) : OracleComp _ _)) _ _
    exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
      simp [requestCalls, requestCallsM]))

/-- The statement's adversary read as a ROM adversary of the two random oracles. -/
noncomputable def romAdvOf (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F :=
  romAdv e₁ R fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))

theorem romAdvOf_advHashCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (q : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) ownCalls q) :
    QueryCostAtMost (romAdvOf e₁ R main pk) advHashCalls q := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_advCalls h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_advCalls h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂) (K := K)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) advCallsM q :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_advCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_advHashCalls e₁ R) h3 _)

theorem romAdvOf_requestCalls
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (n : ℕ) (pk : PK)
    (h : QueryCostAtMost (main pk) signingRequests n) :
    QueryCostAtMost (romAdvOf e₁ R main pk) requestCalls n := by
  have h1 := isWeightBound_simulateQ _ _ _ embedS_requests h
  have h2 := isWeightBound_simulateQ _ _ _ relabelS_requests h1
  have h3 : QueryCostAtMost (mixedAdv (R₁ := R₁) (R₂ := R₂) (K := K)
      (fun pk ↦ simulateQ relabelS (simulateQ embedS (main pk))) pk) requestCallsM n :=
    isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ simAdvM_requestCallsM h2 _)
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ (toNS_requestCalls e₁ R) h3 _)

/-! ## Security with a winning condition -/

/-- `StronglyUnforgeableOnPaths` (`Proof/Transfer/OnPaths.lean`) for a scheme with a winning condition:
every adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings` signing requests, on
every path, wins with probability at most `(q + slack) · 2^-securityBits`. -/
def StronglyUnforgeableWithWin (scheme : SchemeWithWin Seed PK SK Req Resp F)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F,
    (∀ pk : PK, QueryCostAtMost (adversary pk) ownCalls q) →
    (∀ pk : PK, QueryCostAtMost (adversary pk) signingRequests maxSignings) →
      Pr{let b ← runWithRandomPermutation (forgeryGameWithWin scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

/-! ## The game's total permutation calls -/

theorem forgeryGameWithWin_cost (scheme : SchemeWithWin Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) {K s V q n : ℕ}
    (hK : ∀ seed, QueryCostAtMost (scheme.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (scheme.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (scheme.verify pk f) permutationCallCost V)
    (hq : ∀ pk, QueryCostAtMost (main pk) ownCalls q)
    (hn : ∀ pk, QueryCostAtMost (main pk) signingRequests n) :
    QueryCostAtMost (forgeryGameWithWin scheme main) permutationCallCost (K + (q + s * n) + V) := by
  unfold forgeryGameWithWin
  have h0 := isWeightBound_liftM_probComp permutationCallCost (fun _ ↦ rfl) scheme.sampleSeed
  have hrest : ∀ keys : PK × SK, QueryCostAtMost (do
      let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
        (simulateQ
          (QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign keys.2)) (main keys.1)).run
      let verified ← scheme.verify keys.1 forgery
      return scheme.winningCondition log forgery && verified) permutationCallCost
        ((q + s * n) + V) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk)
        (fun t ↦ ownCalls t + s * signingRequests t) (q + s * n) :=
      (hq pk).add_weight ((hn pk).mul_weight s)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
        QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign sk))
      (fun t ↦ ownCalls t + s * signingRequests t) permutationCallCost
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Req →ₒ Resp)))) <$>
            (liftM (RandomPermutationOracles.query t) : OracleComp _ _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            simp [ownCalls, signingRequests]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Req) × Resp)])) (hs sk r)
          simpa [ownCalls, signingRequests] using h) hw
    exact hphase.bind fun z ↦ (hV pk z.1).bind fun _ ↦ isWeightBound_pure _ _ 0
  have := h0.bind fun seed ↦ (hK seed).bind hrest
  refine this.mono (by omega)

/-! ## The end theorem -/

theorem add_sq_le_succ {q slack Q bits k : ℕ} (hQ : Q ≤ 2 ^ (k + 1))
    (hk : 2 * k + 2 + bits ≤ 509) :
    ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have h1 : ((q : ℝ≥0∞) + slack) / ((2 ^ bits : ℕ) : ℝ≥0∞) =
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have he : k + 1 + (508 - k) = 509 := by omega
  have he' : k + 1 + (507 - 2 * k) = 508 - k := by omega
  have h2 : (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ bits :=
    calc (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 = (Q : ℝ≥0∞) ^ 2 / 2 ^ (k + 1 + (508 - k)) := by rw [he]
      _ ≤ (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (508 - k) :=
          sq_div_le_mul_inv_pow (k := k + 1) (508 - k) hQ
      _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ ^ (508 - k) := by
          gcongr
          exact_mod_cast hQ
      _ = (2 : ℝ≥0∞)⁻¹ ^ (507 - 2 * k) := by
          rw [← he']
          exact two_pow_mul_inv_pow (k + 1) (507 - 2 * k)
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ bits := inv_two_pow_le_of_le (by omega)
  rw [h1]
  calc ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509
      ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits + (2 : ℝ≥0∞)⁻¹ ^ bits := by gcongr
    _ = ((q : ℝ≥0∞) + ((slack + 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
        push_cast
        ring

theorem le_succ_mul_inv_two_pow_of_pow_lt {p : ℝ≥0∞} (hp : p ≤ 1) {Q bits k : ℕ} (hb : bits ≤ k)
    (hQ : 2 ^ k < Q) : p ≤ ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  refine hp.trans (one_le_mul_inv_two_pow ?_)
  calc (2 : ℝ≥0∞) ^ bits ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hb
    _ ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ.le
    _ ≤ (Q : ℝ≥0∞) + 1 := le_self_add

/-- For an adversary whose game makes at most `Q` calls of `π` and `π⁻¹` on every path, the ROM
adversary `romAdvOf e₁ R main` wins the ROM game with probability at least the statement's minus
`Q² / 2^509`, and its experiment makes at most `Q` hash calls. -/
theorem forgeryGame_le_rom (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main)}[b = true] ≤
        Pr{let r ← romExperiment R.cut S (romAdvOf e₁ R main)}[r.1 = true] +
          (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      ∀ r ∈ support (romExperiment R.cut S (romAdvOf e₁ R main)), r.2 ≤ Q := by
  have hQH : QueryCostAtMost (rpmGameH e₁ R.len R.rd S fun pk ↦ simulateQ embedS (main pk))
      permCallsH Q := by
    have h := hQ
    rw [forgeryGameWithWin_overPermutation, rpmGame_eq_expand, isWeightBound_expand_iff] at h
    exact h
  have hprob :
      Pr{let b ← runWithRandomPermutation (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main)}[b = true] =
        Pr{let b ← rpmExperimentH e₁ R.len R.rd S fun pk ↦ simulateQ embedS (main pk)}[b = true] := by
    rw [forgeryGameWithWin_overPermutation, rpmGame_eq_expand, runK_expand]
    rfl
  rw [hprob]
  exact rpm_le_romH e₁ R S _ Q hQH

/-- A ROM bound `ε q` in the experiment's hash calls gives the bound `ε Q + Q² / 2^509` for every
adversary of the statement's game whose game makes at most `Q` calls of `π` and `π⁻¹`. -/
theorem rpm_bound (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment R.cut S main), r.2 ≤ q) →
        Pr{let r ← romExperiment R.cut S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  obtain ⟨h1, h2⟩ := forgeryGame_le_rom e₁ R S main Q hQ
  exact h1.trans (add_le_add (hrom Q _ h2) le_rfl)

/-- Security at the adversary's own count: if `RomBoundOwn` holds with `slack` and `honest`, and key
generation, signing and verification over `π` make at most `K`, `s` and `V` permutation calls with
`K + maxRequests · s + V` at most `2^k` and at most `honest`, `bits ≤ k` and `2k + 2 + bits ≤ 509`, then
the scheme is strongly unforgeable over `π` at `bits` bits with the constant `slack + 1`. -/
theorem stronglyUnforgeable_of_romBoundOwn (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    {bits slack maxRequests honest K s V k : ℕ} (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hrom : RomBoundOwn R.cut S bits slack maxRequests honest)
    (hK : ∀ seed, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).verify pk f) permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ k) (hhonest : K + maxRequests * s + V ≤ honest) :
    StronglyUnforgeableWithWin (S.overPermutation e₁ R.len R.rd) maxRequests (slack + 1) bits := by
  intro q main hq hn
  rcases le_or_gt q (2 ^ k) with hcap | hcap
  · set Q := K + (q + s * maxRequests) + V with hQdef
    have hQ : QueryCostAtMost (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main) permutationCallCost Q :=
      forgeryGameWithWin_cost _ main hK hs hV hq hn
    have hcomm : s * maxRequests = maxRequests * s := Nat.mul_comm _ _
    have hQle : Q ≤ 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    obtain ⟨h1, h2⟩ := forgeryGame_le_rom e₁ R S main Q hQ
    have hrom' := hrom q (romAdvOf e₁ R main)
      (fun pk ↦ romAdvOf_advHashCalls e₁ R main q pk (hq pk))
      (fun pk ↦ romAdvOf_requestCalls e₁ R main maxRequests pk (hn pk))
      (fun r hr ↦ (h2 r hr).trans (by omega))
    refine (h1.trans (add_le_add hrom' le_rfl)).trans ?_
    exact add_sq_le_succ hQle hk
  · have := le_succ_mul_inv_two_pow_of_pow_lt
      (p := Pr{let b ← runWithRandomPermutation (forgeryGameWithWin (S.overPermutation e₁ R.len R.rd) main)}[
        b = true])
      (prEvent_le_one _) hbits (Q := q + slack) (by omega)
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

/-- The same from `RomBoundAdv`, which has no bound on the experiment's count. -/
theorem stronglyUnforgeable_of_romBoundAdv (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    {bits slack maxRequests K s V k : ℕ} (hbits : bits ≤ k) (hk : 2 * k + 2 + bits ≤ 509)
    (hrom : RomBoundAdv R.cut S bits slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).generateKeys seed)
      permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost ((S.overPermutation e₁ R.len R.rd).verify pk f) permutationCallCost V)
    (hsmall : K + maxRequests * s + V ≤ 2 ^ k) :
    StronglyUnforgeableWithWin (S.overPermutation e₁ R.len R.rd) maxRequests (slack + 1) bits :=
  stronglyUnforgeable_of_romBoundOwn e₁ R S hbits hk (fun q main hq hn _ ↦ hrom q main hq hn)
    hK hs hV hsmall le_rfl

end SufCma

end leanSphincs.Transfer
end

end
