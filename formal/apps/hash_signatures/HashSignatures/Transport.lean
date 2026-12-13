module

public import Common.WithHash
public import HashSignatures.WithHash
public import Common.QueryCost
public import Common.Rerun

@[expose] public section

/-!
# A SUF-CMA game through maps of the seeds, the keys, the answers and the forgeries

A scheme (`Common.SufCma.Scheme`, over `π`) whose algorithms are a hash-query
scheme's (`Common.SufCma.SchemeWithHash`) with each query answered by Keccak-256 over `π`, through
maps of the seeds, the keys, the signing answers and the forgeries, has the hash-query scheme's
game, adversary by adversary (`forgeryGame_eq`: the adversary against the scheme, its
public key, its signing answers and its forgery read through the maps, is one against the hash-query
scheme, with the same queries, `mapAdversary_cost`).
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace Common.SufCma.Transport

variable {Seed Seed₁ Seed₂ PK₁ PK₂ SK₁ SK₂ Req Resp₁ Resp₂ F₁ F₂ : Type}

local notation "σ" => schemeHashOverPermutation

/-- A signing log, every answer read through `φ`. -/
def mapLog (φ : Resp₁ → Resp₂) (log : QueryLog (Req →ₒ Resp₁)) : QueryLog (Req →ₒ Resp₂) :=
  log.map fun entry ↦ ⟨entry.1, φ entry.2⟩

theorem mapLog_length (φ : Resp₁ → Resp₂) (log : QueryLog (Req →ₒ Resp₁)) :
    (mapLog φ log).length = log.length :=
  List.length_map _

theorem mem_mapLog {φ : Resp₁ → Resp₂} {log : QueryLog (Req →ₒ Resp₁)}
    {entry : (t : (Req →ₒ Resp₂).Domain) × (Req →ₒ Resp₂).Range t} :
    entry ∈ mapLog φ log ↔ ∃ original ∈ log, (⟨original.1, φ original.2⟩ :
      (t : (Req →ₒ Resp₂).Domain) × (Req →ₒ Resp₂).Range t) = entry :=
  List.mem_map

/-- An answer read through `φ` is `some b` exactly when it is `some (ψ b)`, for `ψ` the inverse of
`φ`. -/
theorem map_eq_some_iff {φ : Resp₁ → Resp₂} {ψ : Resp₂ → Resp₁} (hψφ : ∀ a, ψ (φ a) = a)
    (hφψ : ∀ b, φ (ψ b) = b) (answer : Option Resp₁) (b : Resp₂) :
    Option.map φ answer = some b ↔ answer = some (ψ b) := by
  rcases answer with _ | a
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact (hψφ a).symm
    · rintro rfl
      exact hφψ b

/-- The signer returned `b` in a log read through `φ` exactly when it returned `ψ b` in the log, for
`ψ` the inverse of `φ`. -/
theorem signerReturnedForgery_mapLog {Message S₁ S₂ : Type} {φ : S₁ → S₂} {ψ : S₂ → S₁}
    (hψφ : ∀ a, ψ (φ a) = a) (hφψ : ∀ b, φ (ψ b) = b) (messageOf : Req → Message)
    (log : QueryLog (Req →ₒ Option S₁)) (message : Message) (b : S₂) :
    SignerReturnedForgery messageOf (mapLog (Option.map φ) log) message b ↔
      SignerReturnedForgery messageOf log message (ψ b) := by
  constructor
  · rintro ⟨entry, hentry, hmessage, hanswer⟩
    obtain ⟨original, horiginal, rfl⟩ := mem_mapLog.mp hentry
    exact ⟨original, horiginal, hmessage, (map_eq_some_iff hψφ hφψ _ _).mp hanswer⟩
  · rintro ⟨entry, hentry, hmessage, hanswer⟩
    exact ⟨⟨entry.1, Option.map φ entry.2⟩, mem_mapLog.mpr ⟨entry, hentry, rfl⟩, hmessage,
      (map_eq_some_iff hψφ hφψ _ _).mpr hanswer⟩

/-- An adversary's oracles against a scheme answering `Resp₂`, from those of one answering `Resp₁`:
the permutation's queries forwarded, the signing oracle's answers read through `φ`. -/
def mapAnswers (φ : Resp₁ → Resp₂) :
    QueryImpl (RandomPermutationOracles + (Req →ₒ Resp₂))
      (OracleComp (RandomPermutationOracles + (Req →ₒ Resp₁)))
  | .inl t => liftM ((RandomPermutationOracles + (Req →ₒ Resp₁)).query (.inl t))
  | .inr r => φ <$> liftM ((RandomPermutationOracles + (Req →ₒ Resp₁)).query (.inr r))

/-- The statement's game's oracles: the permutation's queries lifted, the signing oracle logging. -/
abbrev statementGameImpl (S : Scheme Seed PK₂ SK₂ Req Resp₂ F₂) (sk : SK₂) :=
  QueryImpl.ofLift RandomPermutationOracles
      (WriterT (QueryLog (Req →ₒ Resp₂)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Req →ₒ Resp₂) (S.sign sk)

/-- **The adversary's run, through the map**: run against the scheme with the key
`skMap sk`, an adversary's run is its run against the hash-query scheme with the key `sk`, the
signing answers read through `φ`, the log read through `φ`. -/
theorem run_gameImpl (S₁ : Scheme Seed₁ PK₁ SK₁ Req Resp₁ F₁)
    (S₂ : Scheme Seed₂ PK₂ SK₂ Req Resp₂ F₂) (skMap : SK₁ → SK₂) (φ : Resp₁ → Resp₂)
    (hsign : ∀ sk r, S₂.sign (skMap sk) r = φ <$> S₁.sign sk r) (sk : SK₁)
    {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) α) :
    (simulateQ (statementGameImpl S₂ (skMap sk)) oa).run =
      (fun z ↦ (z.1, mapLog φ z.2)) <$>
        (simulateQ (statementGameImpl S₁ sk) (simulateQ (mapAnswers φ) oa)).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [mapLog]
  | query_bind t k ih =>
    rcases t with t | r
    · have h₂ : (statementGameImpl S₂ (skMap sk) (.inl t)).run =
          (·, ∅) <$> (liftM (RandomPermutationOracles.query t) :
            OracleComp RandomPermutationOracles _) := rfl
      have h₁ : (simulateQ (statementGameImpl S₁ sk) (mapAnswers φ (.inl t))).run =
          (·, ∅) <$> (liftM (RandomPermutationOracles.query t) :
            OracleComp RandomPermutationOracles _) := by
        simp only [mapAnswers, simulateQ_spec_query]
        rfl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, WriterT.run_bind', h₂, h₁, ih, bind_map_left, map_bind,
        Functor.map_map]
      refine bind_congr fun u ↦ ?_
      congr 1
    · have h₂ : (statementGameImpl S₂ (skMap sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
          S₂.sign (skMap sk) r := by
        simp [statementGameImpl]
      have h₁ : (simulateQ (statementGameImpl S₁ sk) (mapAnswers φ (.inr r))).run =
          (fun u ↦ (φ u, [⟨r, u⟩])) <$> S₁.sign sk r := by
        have hs : (statementGameImpl S₁ sk (.inr r)).run =
            (fun u ↦ (u, [⟨r, u⟩])) <$> S₁.sign sk r := by
          simp [statementGameImpl]
        simp only [mapAnswers, simulateQ_map, simulateQ_spec_query, WriterT.run_map']
        rw [hs, Functor.map_map]
        rfl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, WriterT.run_bind', h₂, h₁, hsign, ih,
        bind_map_left, map_bind, Functor.map_map]
      refine bind_congr fun u ↦ ?_
      congr 1

/-- The adversary against the hash-query scheme that runs `main` against the scheme: the
public key read through `pkMap`, the signing answers through `φ`, the forgery through `ψ`. -/
def mapAdversary (pkMap : PK₁ → PK₂) (φ : Resp₁ → Resp₂) (ψ : F₂ → F₁)
    (main : PK₂ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) F₂) (pk : PK₁) :
    OracleComp (RandomPermutationOracles + (Req →ₒ Resp₁)) F₁ :=
  ψ <$> simulateQ (mapAnswers φ) (main (pkMap pk))

/-- The map of an adversary adds no query. -/
theorem mapAdversary_cost (pkMap : PK₁ → PK₂) (φ : Resp₁ → Resp₂) (ψ : F₂ → F₁)
    (main : PK₂ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) F₂)
    (w : RandomPermutationOracles.Domain ⊕ Req → ℕ) {n : ℕ} (pk : PK₁)
    (h : QueryCostAtMost (main (pkMap pk)) w n) :
    QueryCostAtMost (mapAdversary pkMap φ ψ main pk) w n := by
  unfold mapAdversary
  refine isWeightBound_map _ (isWeightBound_simulateQ _ w w (fun t ↦ ?_) h)
  rcases t with t | r
  · exact (isWeightBound_query _ _).mono le_rfl
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono le_rfl)

/-- **The same game**: when one scheme samples another's seeds through `seedMap`, generates
the keys of `seedMap seed` as the other does of `seed` through `pkMap` and `skMap`, signs with
`skMap sk` as the other signs with `sk` through `φ`, verifies a forgery under `pkMap pk` as the
other verifies the forgery through `ψ` under `pk`, and wins on a log read through `φ` as the other
wins on the log with the forgery through `ψ`, its game against `main` is the other's against
`mapAdversary pkMap φ ψ main`. -/
theorem forgeryGame_eq_of_scheme (S₁ : Scheme Seed₁ PK₁ SK₁ Req Resp₁ F₁)
    (S₂ : Scheme Seed₂ PK₂ SK₂ Req Resp₂ F₂) (seedMap : Seed₁ → Seed₂) (pkMap : PK₁ → PK₂)
    (skMap : SK₁ → SK₂) (φ : Resp₁ → Resp₂) (ψ : F₂ → F₁)
    (hsample : S₂.sampleSeed = seedMap <$> S₁.sampleSeed)
    (hkeygen : ∀ seed, S₂.generateKeys (seedMap seed) =
      (fun keys ↦ (pkMap keys.1, skMap keys.2)) <$> S₁.generateKeys seed)
    (hsign : ∀ sk r, S₂.sign (skMap sk) r = φ <$> S₁.sign sk r)
    (hverify : ∀ pk f, S₂.verify (pkMap pk) f = S₁.verify pk (ψ f))
    (hwin : ∀ log f, S₂.winningCondition (mapLog φ log) f = S₁.winningCondition log (ψ f))
    (main : PK₂ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) F₂) :
    forgeryGame S₂ main = forgeryGame S₁ (mapAdversary pkMap φ ψ main) := by
  unfold forgeryGame mapAdversary
  rw [hsample, liftM_map, bind_map_left]
  refine bind_congr fun seed ↦ ?_
  rw [hkeygen, bind_map_left]
  refine bind_congr fun keys ↦ ?_
  rcases keys with ⟨pk, sk⟩
  dsimp only
  have h := run_gameImpl S₁ S₂ skMap φ hsign sk (main (pkMap pk))
  simp only [statementGameImpl] at h
  rw [h, simulateQ_map, WriterT.run_map', bind_map_left, bind_map_left]
  refine bind_congr fun z ↦ ?_
  simp only [Prod.map, id, hverify, hwin]

/-- **The same game**, the other scheme a hash-query scheme with its queries answered by
Keccak-256 over `π` (`forgeryGame_eq_of_scheme`). -/
theorem forgeryGame_eq (S₁ : SchemeWithHash Seed₁ PK₁ SK₁ Req Resp₁ F₁)
    (S₂ : Scheme Seed₂ PK₂ SK₂ Req Resp₂ F₂) (seedMap : Seed₁ → Seed₂) (pkMap : PK₁ → PK₂)
    (skMap : SK₁ → SK₂) (φ : Resp₁ → Resp₂) (ψ : F₂ → F₁)
    (hsample : S₂.sampleSeed = seedMap <$> S₁.sample)
    (hkeygen : ∀ seed, S₂.generateKeys (seedMap seed) =
      (fun keys ↦ (pkMap keys.1, skMap keys.2)) <$> simulateQ σ (S₁.keygen seed))
    (hsign : ∀ sk r, S₂.sign (skMap sk) r = φ <$> simulateQ σ (S₁.sign sk r))
    (hverify : ∀ pk f, S₂.verify (pkMap pk) f = simulateQ σ (S₁.verify pk (ψ f)))
    (hwin : ∀ log f, S₂.winningCondition (mapLog φ log) f = S₁.win log (ψ f))
    (main : PK₂ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) F₂) :
    forgeryGame S₂ main = forgeryGameWithHash S₁ (mapAdversary pkMap φ ψ main) :=
  forgeryGame_eq_of_scheme
    { sampleSeed := S₁.sample, generateKeys := fun seed ↦ simulateQ σ (S₁.keygen seed),
      sign := fun sk r ↦ simulateQ σ (S₁.sign sk r), verify := fun pk f ↦ simulateQ σ (S₁.verify pk f),
      winningCondition := S₁.win }
    S₂ seedMap pkMap skMap φ ψ hsample hkeygen hsign hverify hwin main

/-! ## A winning condition read on short logs -/

/-- **The signing log has at most the requests' entries**: an adversary that makes at most `n`
signing requests on every path (`signingRequestCost`) leaves a log of at most `n` entries. -/
theorem log_length_le (S : Scheme Seed PK₂ SK₂ Req Resp₂ F₂) (sk : SK₂) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) α) {n : ℕ}
    (hn : QueryCostAtMost oa signingRequestCost n) {z : α × QueryLog (Req →ₒ Resp₂)}
    (hz : z ∈ support (simulateQ (statementGameImpl S sk) oa).run) : z.2.length ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure a =>
    simp at hz
    subst hz
    simp
  | query_bind t k ih =>
    unfold QueryCostAtMost at hn
    rw [isQueryBound_query_bind_iff] at hn
    obtain ⟨hcost, hrest⟩ := hn
    rcases t with t | r
    · have h₂ : (statementGameImpl S sk (.inl t)).run =
          (·, ∅) <$> (liftM (RandomPermutationOracles.query t) :
            OracleComp RandomPermutationOracles _) := rfl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, WriterT.run_bind', h₂, bind_map_left,
        mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨u, -, z', hz', rfl⟩ := hz
      have := ih u (hrest u) hz'
      simpa [signingRequestCost] using this
    · have h₂ : (statementGameImpl S sk (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
          S.sign sk r := by
        simp [statementGameImpl]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, WriterT.run_bind', h₂, bind_map_left,
        mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨u, -, z', hz', rfl⟩ := hz
      have := ih u (hrest u) hz'
      simp only [signingRequestCost] at hcost this
      simp only [Prod.map_snd, List.length_append, List.length_singleton]
      omega

/-- **Winning conditions that agree on logs of at most `n` entries make the same game** against an
adversary of at most `n` signing requests on every path (`log_length_le`). -/
theorem forgeryGame_winningCondition_congr (S : Scheme Seed PK₂ SK₂ Req Resp₂ F₂)
    (winningCondition : QueryLog (Req →ₒ Resp₂) → F₂ → Bool) {n : ℕ}
    (hwin : ∀ log f, log.length ≤ n → winningCondition log f = S.winningCondition log f)
    (main : PK₂ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp₂)) F₂)
    (hn : ∀ pk, QueryCostAtMost (main pk) signingRequestCost n) :
    forgeryGame { S with winningCondition } main = forgeryGame S main := by
  unfold forgeryGame
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  rcases keys with ⟨pk, sk⟩
  dsimp only
  refine bind_congr_of_forall_mem_support _ fun z hz ↦ ?_
  rcases z with ⟨forgery, log⟩
  have hlen := log_length_le S sk (main pk) (hn pk) hz
  simp only [hwin log forgery hlen]

end Common.SufCma.Transport
