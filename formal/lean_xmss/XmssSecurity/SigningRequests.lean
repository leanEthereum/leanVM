module

public import XmssSecurity.Natural
import VCVio.OracleComp.QueryTracking.WeightedCap

/-!
# Signing requests on a winning leanXMSS transcript

Truncating an adversary before its first request beyond the lifetime preserves every original win:
a longer transcript repeats a leaf index, whatever the signer answered, and loses. The truncated
adversary makes at most `lifetime` signing requests and no more permutation calls of its own than
the original. A bound for capped ROM games thus gives a bound on the real game with only the
direct-query budget.
-/

public section

open OracleComp OracleSpec Common Common.SufCma LeanXmss LeanXmss.RandomPermutationModel
open scoped ENNReal

namespace LeanXmss.RequestLimit

private abbrev Inputs := RandomPermutationOracles + SigningOracleSpec
private abbrev Log := QueryLog SigningOracleSpec
private abbrev Edges := PermutationEdges LeanVM.Semantics.KeccakState

private noncomputable def clip (d : Forgery) (n : Nat) (p : OracleComp Inputs Forgery) :=
  (fun x => x.getD d) <$> WeightedCap.capCompOpt signingRequestCost n p

private theorem clip_pure (d f : Forgery) (n : Nat) : clip d n (pure f) = pure f := by
  simp [clip, WeightedCap.capCompOpt_pure]

private theorem clip_step (d : Forgery) (n : Nat) (t : Inputs.Domain)
    (next : Inputs.Range t → OracleComp Inputs Forgery) :
    clip d n (liftM (Inputs.query t) >>= next) =
      if signingRequestCost t ≤ n then
        liftM (Inputs.query t) >>= fun u => clip d (n - signingRequestCost t) (next u)
      else pure d := by
  by_cases h : signingRequestCost t ≤ n <;> simp [clip, WeightedCap.capCompOpt_query_bind, h]

private theorem budgets (d : Forgery) (p : OracleComp Inputs Forgery) :
    ∀ n q, QueryCostAtMost p adversaryPermutationCost q →
      QueryCostAtMost (clip d n p) signingRequestCost n ∧
      QueryCostAtMost (clip d n p) adversaryPermutationCost q := by
  induction p using OracleComp.inductionOn with
  | pure f => intros; rw [clip_pure]; simp [QueryCostAtMost]
  | query_bind t next ih =>
    intro n q h
    rw [clip_step]
    split
    next ht =>
      rw [QueryCostAtMost, isQueryBound_query_bind_iff] at h
      simp only [QueryCostAtMost, isQueryBound_query_bind_iff]
      exact ⟨⟨ht, fun u => (ih u _ _ (h.2 u)).1⟩, h.1, fun u => (ih u _ _ (h.2 u)).2⟩
    next => simp [QueryCostAtMost]

private abbrev Signer := SigningRequest → OracleComp RandomPermutationOracles (Option Signature)

private noncomputable abbrev play (sign : Signer) (p : OracleComp Inputs Forgery)
    (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) :=
  (simulateQ (QueryImpl.ofLift RandomPermutationOracles
    (WriterT Log (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := SigningOracleSpec) sign) p).run >>=
      fun z => k z.1 z.2

private def fragment (t : Inputs.Domain) (r : Inputs.Range t) : Log :=
  match t with
  | .inl _ => []
  | .inr s => [⟨s, r⟩]

private noncomputable def step (sign : Signer) (t : Inputs.Domain) :
    OracleComp RandomPermutationOracles (Inputs.Range t) :=
  match t with
  | .inl w => liftM (RandomPermutationOracles.query w)
  | .inr s => sign s

private theorem play_step (sign : Signer) (t : Inputs.Domain)
    (p : Inputs.Range t → OracleComp Inputs Forgery)
    (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) :
    play sign (liftM (Inputs.query t) >>= p) k = step sign t >>= fun r =>
      play sign (p r) (fun f tail => k f (fragment t r ++ tail)) := by
  unfold play
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind']
  cases t with
  | inl w => simp [step, fragment, bind_assoc]; rfl
  | inr s => simp [step, fragment, bind_assoc]

private noncomputable abbrev win (c : OracleComp RandomPermutationOracles Bool) (e : Edges) :=
  Pr{let b ← (simulateQ lazyRandomPermutationOracles c).run' e}[b = true]

private theorem win_bind_le {α : Type} (p : OracleComp RandomPermutationOracles α)
    (k k' : α → OracleComp RandomPermutationOracles Bool) (e : Edges)
    (h : ∀ x e', win (k x) e' ≤ win (k' x) e') : win (p >>= k) e ≤ win (p >>= k') e := by
  unfold win
  rw [run'_simulateQ_bind, run'_simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => h x.1 x.2

private theorem win_bind_zero {α : Type} (p : OracleComp RandomPermutationOracles α)
    (k : α → OracleComp RandomPermutationOracles Bool) (e : Edges)
    (h : ∀ x e', win (k x) e' = 0) : win (p >>= k) e = 0 := by
  apply le_antisymm _ (bot_le)
  unfold win
  rw [run'_simulateQ_bind]
  exact prEvent_bind_le_of_forall_le _ _ _ fun x => (h x.1 x.2).le

private theorem win_clip (sign : Signer) (d : Forgery) (p : OracleComp Inputs Forgery) :
    ∀ n (k : Forgery → Log → OracleComp RandomPermutationOracles Bool) e,
    (∀ f log, n < log.length → ∀ s, win (k f log) s = 0) →
    win (play sign p k) e ≤ win (play sign (clip d n p) k) e := by
  induction p using OracleComp.inductionOn with
  | pure f => intro n k e _; rw [clip_pure]
  | query_bind t next ih =>
    intro n k e h
    rw [clip_step, play_step]
    split
    next ht =>
      rw [play_step]
      apply win_bind_le
      intro r e'
      apply ih
      intro f tail hlen s
      apply h
      have hf : (fragment t r).length = signingRequestCost t := by cases t <;> rfl
      rw [List.length_append, hf]
      omega
    next ht =>
      rw [win_bind_zero]
      · exact bot_le
      · intro r s
        apply win_bind_zero
        intro z s'
        apply h
        have hf : (fragment t r).length = signingRequestCost t := by cases t <;> rfl
        rw [List.length_append, hf]
        omega

/-- Weakening a transcript condition can only increase the probability of winning.
The key generator, signer, adversary, and verifier run against the same permutation. -/
theorem forgeryGame_event_mono
    (V : Common.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery)
    (left right : QueryLog SigningOracleSpec → Forgery → Bool)
    (implies : ∀ log f, left log f = true → right log f = true)
    (main : PublicKey → OracleComp (RandomPermutationOracles + SigningOracleSpec) Forgery) :
    Pr{let b ← Common.runWithRandomPermutation (forgeryGame { V with winningCondition := left } main)}[b = true] ≤
      Pr{let b ← Common.runWithRandomPermutation (forgeryGame { V with winningCondition := right } main)}[b = true] := by
  unfold forgeryGame
  apply win_bind_le
  intro seed _
  apply win_bind_le
  rintro ⟨pk,sk⟩ _
  apply win_bind_le
  rintro ⟨f,log⟩ _
  apply win_bind_le
  intro b edges
  by_cases ok : left log f = true
  · simp only [ok,implies log f ok,le_refl]
  · simp [Bool.eq_false_iff.mpr ok,win,StateT.run'_eq]

private theorem vcv_win (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true)) =
      win (forgeryGame sufCmaSchemeVcv fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)) [] := by
  rw [Rpm.Pr_run]
  exact (Rpm.SufCma.run_forgeryGame_evalDistEq sufCmaScheme sufCmaSchemeVcv
    toProbComp_sampleSecretKey toOracleComp_generateKeys toOracleComp_sign toOracleComp_verify
    sufCmaScheme_winningCondition a).prEvent_eq _

/-- A leanXMSS game admits lifetime truncation when its VCVio interpretation preserves
winning probabilities for every adversary and every transcript longer than the lifetime loses.
The comparison preserves the adversary's direct-call bound and uses the same shared permutation. -/
theorem exists_capped_for_event
    (C : Rpm.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery)
    (V : Common.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery)
    (read : ∀ a, ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame C a)) (· = true)) =
      Pr{let b ← Common.runWithRandomPermutation (forgeryGame V fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk))}[b = true])
    (loses : ∀ (log : QueryLog SigningOracleSpec) f, lifetime < log.length → V.winningCondition log f = false)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    ∃ b : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery,
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) ∧
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.signingRequestCost lifetime) ∧
      Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame C a)) (· = true) ≤
        Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame C b)) (· = true) := by
  let d : Forgery := ⟨⟨Vector.replicate 36 0⟩, ⟨Vector.replicate signatureByteCount 0⟩⟩
  let b := fun pk ↦ Rpm.SufCma.ofAdversaryOracleComp
    (clip d lifetime (Rpm.SufCma.adversaryToOracleComp (a pk)))
  have clip_eq pk : Rpm.SufCma.adversaryToOracleComp (b pk) =
      clip d lifetime (Rpm.SufCma.adversaryToOracleComp (a pk)) :=
    Rpm.SufCma.adversaryToOracleComp_ofAdversaryOracleComp _
  have direct pk : QueryCostAtMost (Rpm.SufCma.adversaryToOracleComp (a pk)) adversaryPermutationCost q := by
    rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
    exact hd pk
  refine ⟨b, ?_, ?_, ?_⟩
  · intro pk
    rw [Rpm.SufCma.adversaryPermutationCost_eq (SigningResponse := Option Signature),
      Rpm.SufCma.queryCostAtMost_adversary_iff, clip_eq]
    exact (budgets d _ _ _ (direct pk)).2
  · intro pk
    rw [Rpm.SufCma.signingRequestCost_eq (SigningResponse := Option Signature),
      Rpm.SufCma.queryCostAtMost_adversary_iff, clip_eq]
    exact (budgets d _ _ _ (direct pk)).1
  apply (Rat.cast_le (K := ℝ)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (Rpm.Pr_nonneg _ _))).mp
  rw [read, read]
  simp only [clip_eq]
  unfold forgeryGame
  apply win_bind_le
  intro seed e
  apply win_bind_le
  rintro ⟨pk, sk⟩ s
  let finish := fun (f : Forgery) (log : Log) => do
    let verified ← V.verify pk f
    pure (V.winningCondition log f && verified)
  apply win_clip (V.sign sk) d (Rpm.SufCma.adversaryToOracleComp (a pk)) lifetime finish s
  intro f log h edges
  apply win_bind_zero
  intro b s
  simp [loses log f h, win, StateT.run'_eq]

/-- A log with more requests than leaves must repeat a leaf, irrespective of the responses. -/
theorem reused_of_lifetime_lt {α : Type} (log : List α) (leaf : α → LeafIndex)
    (h : lifetime < log.length) : ¬ (log.map leaf).Nodup := by
  intro nodup
  have bound := nodup.length_le_card
  simp only [List.length_map, Fintype.card_fin] at bound
  exact Nat.not_lt_of_ge bound h

/-- Every adversary with a direct-query bound has a lifetime-capped adversary with the same
direct-query bound and at least as much probability of winning the real byte-level game. -/
theorem exists_capped (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q : Nat)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    ∃ b : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery,
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) ∧
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.signingRequestCost lifetime) ∧
      Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme a)) (· = true) ≤
        Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame sufCmaScheme b)) (· = true) := by
  apply exists_capped_for_event sufCmaScheme sufCmaSchemeVcv vcv_win _ a q hd
  intro log f h
  have invalid : ¬ SigningTranscript.NoLeafIndexReusedVcv log :=
    reused_of_lifetime_lt log _ h
  change decide (SigningTranscript.NoLeafIndexReusedVcv log ∧ _) = false
  simp [invalid]

end LeanXmss.RequestLimit

end
