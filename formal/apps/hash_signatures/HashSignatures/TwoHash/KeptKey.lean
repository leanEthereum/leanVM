module

public import HashSignatures.TwoHash.AdvBudget

/-!
# A kept key, with two hashes

A scheme's signer may derive what it signs with from a kept secret key at each signature, as key
generation derived it (`KeptKey`). In the random-oracle game these derivations are cache hits, so
the scheme `S` and its kept-key form `K.scheme` have the same game in distribution
(`KeptKey.prob_romExperiment_eq`), and a bound at the adversary's own count passes from one to the
other (`KeptKey.romBoundAdv`). This is `Common.StaticSwap`'s kept key, with two hashes.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common.TwoHash

variable {R₁ R₂ K Seed PK SK Req Resp F D : Type} [SampleableType R₁] [SampleableType R₂]

/-- A run of a game in the random-oracle model from the cache `c`. -/
noncomputable abbrev romRunC {α : Type} (x : OracleComp (World R₁ R₂) α)
    (c : (RoSpec R₁ R₂).QueryCache) : ProbComp (α × (RoSpec R₁ R₂).QueryCache) :=
  (simulateQ (RoSpec R₁ R₂).romImpl x).run c

theorem romRunC_bind {α β : Type} (x : OracleComp (World R₁ R₂) α)
    (f : α → OracleComp (World R₁ R₂) β) (c : (RoSpec R₁ R₂).QueryCache) :
    romRunC (x >>= f) c = romRunC x c >>= fun z ↦ romRunC (f z.1) z.2 := by
  simp only [romRunC, simulateQ_bind, StateT.run_bind]

theorem romRunC_map {α β : Type} (f : α → β) (x : OracleComp (World R₁ R₂) α)
    (c : (RoSpec R₁ R₂).QueryCache) :
    romRunC (f <$> x) c = (fun p ↦ (f p.1, p.2)) <$> romRunC x c := by
  simp only [romRunC, simulateQ_map, StateT.run_map]

theorem romRunC_bind_evalDistEq {α β : Type} {x y : OracleComp (World R₁ R₂) α}
    {f g : α → OracleComp (World R₁ R₂) β} {c : (RoSpec R₁ R₂).QueryCache}
    (hxy : romRunC x c =ᵈ romRunC y c)
    (hfg : ∀ z ∈ support (romRunC y c), romRunC (f z.1) z.2 =ᵈ romRunC (g z.1) z.2) :
    romRunC (x >>= f) c =ᵈ romRunC (y >>= g) c := by
  rw [romRunC_bind, romRunC_bind]
  refine (hxy.bind_left _).trans ?_
  let : MeasurableSpace (β × (RoSpec R₁ R₂).QueryCache) := ⊤
  exact EvalDistEq.of_evalDist_eq
    (evalDist_bind_congr_of_support _ _ _ fun a ha ↦ (hfg a ha).evalDist_eq)

theorem fst_mem_support_romRunC {α : Type} {x : OracleComp (World R₁ R₂) α}
    {c : (RoSpec R₁ R₂).QueryCache} {z : α × (RoSpec R₁ R₂).QueryCache}
    (h : z ∈ support (romRunC x c)) : z.1 ∈ support x :=
  support_simulateQ_run'_subset (RoSpec R₁ R₂).romImpl x c (by
    rw [StateT.run'_eq]; simp only [support_map]; exact ⟨z, h, rfl⟩)

/-- An output of a scheme's computation with its hashes answered is one of the computation's. -/
theorem mem_support_of_simulateQ {ι : Type} {spec : OracleSpec ι} {ι' : Type}
    {spec' : OracleSpec ι'} (impl : QueryImpl spec (OracleComp spec')) {α : Type}
    (X : OracleComp spec α) (a : α) (h : a ∈ support (simulateQ impl X)) : a ∈ support X := by
  induction X using OracleComp.inductionOn with
  | pure b => simpa using h
  | query_bind t k ih =>
    rw [simulateQ_query_bind, mem_support_bind_iff] at h
    obtain ⟨u, -, hu⟩ := h
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query t u, ih u hu⟩

/-- The game's oracles: the world forwarded, the signing oracle logging. -/
abbrev gameOracles {SK' : Type} (cut : K → R₂ → R₂)
    (X : SchemeWithTwoHashes R₁ R₂ K Seed PK SK' Req Resp F) (sk : SK') :=
  QueryImpl.ofLift (World R₁ R₂) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp (World R₁ R₂))) +
    signingOracle cut X sk

omit [SampleableType R₁] [SampleableType R₂] in
theorem gameOracles_inl {SK' : Type} (cut : K → R₂ → R₂)
    (X : SchemeWithTwoHashes R₁ R₂ K Seed PK SK' Req Resp F) (sk : SK') (t : (World R₁ R₂).Domain) :
    (gameOracles cut X sk (.inl t)).run =
      (·, ∅) <$> (liftM ((World R₁ R₂).query t) : OracleComp (World R₁ R₂) _) := rfl

omit [SampleableType R₁] [SampleableType R₂] in
theorem gameOracles_inr {SK' : Type} (cut : K → R₂ → R₂)
    (X : SchemeWithTwoHashes R₁ R₂ K Seed PK SK' Req Resp F) (sk : SK') (r : Req) :
    (gameOracles cut X sk (.inr r)).run =
      (fun u ↦ (u, [⟨r, u⟩])) <$> simulateQ (hashW cut) (X.sign sk r) := by
  simp [gameOracles, signingOracle]

namespace KeptKey

variable {SK' : Type} {S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F} (K' : KeptKey S D SK')
  (cut : K → R₂ → R₂)

/-- The signer's derivation reruns key generation's: in the random-oracle model, from a cache that
holds what `derive seed` queried, `rederive` of the kept key returns the derived value, querying
nothing new. -/
def Reruns : Prop :=
  ∀ (seed : Seed) (c : (RoSpec R₁ R₂).QueryCache),
    ∀ z ∈ support (romRunC (simulateQ (hashW cut) (K'.derive seed)) c), ∀ c', z.2 ≤ c' →
      romRunC (simulateQ (hashW cut) (K'.rederive (K'.keep seed z.1))) c' = pure (z.1, c')

/-- The adversary's phase, in the random-oracle model: from a cache on which the kept key's
derivation returns `d` querying nothing new, the phase against `K'.scheme` with the kept key is the
phase against `S` with a key of derivation `d`, in distribution. -/
theorem phase_evalDistEq (key : SK') (d : D) (c₁ : (RoSpec R₁ R₂).QueryCache)
    (hd : ∀ c, c₁ ≤ c → romRunC (simulateQ (hashW cut) (K'.rederive key)) c = pure (d, c))
    (sk : SK) (hsk : S.sign sk = K'.signWith d) {β : Type}
    (M : OracleComp (World R₁ R₂ + (Req →ₒ Resp)) β) :
    ∀ c, c₁ ≤ c → romRunC (simulateQ (gameOracles cut K'.scheme key) M).run c =ᵈ
      romRunC (simulateQ (gameOracles cut S sk) M).run c := by
  induction M using OracleComp.inductionOn with
  | pure a => intro c _; exact EvalDistEq.rfl
  | query_bind t k ih =>
    intro c hc
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind']
    rcases t with t | r
    · rw [gameOracles_inl, gameOracles_inl]
      refine romRunC_bind_evalDistEq EvalDistEq.rfl fun z hz ↦ ?_
      rw [romRunC_map, romRunC_map]
      exact (ih z.1.1 z.2 (le_trans hc (le_of_mem_support_run _ _ hz))).map _
    · rw [gameOracles_inr, gameOracles_inr, hsk]
      have hfirst : ∀ {γ : Type} (g : Resp → γ),
          romRunC (g <$> simulateQ (hashW cut) (K'.scheme.sign key r)) c =
            romRunC (g <$> simulateQ (hashW cut) (K'.signWith d r)) c := by
        intro γ g
        simp only [KeptKey.scheme, romRunC_map, simulateQ_bind, romRunC_bind, hd c hc, pure_bind]
      refine romRunC_bind_evalDistEq (by rw [hfirst]) fun z hz ↦ ?_
      rw [romRunC_map, romRunC_map]
      exact (ih z.1.1 z.2 (le_trans hc (le_of_mem_support_run _ _ hz))).map _

/-- **The game against `K'.scheme` is the game against `S`, in distribution**, in the random-oracle
model from any cache, when the signer's derivation reruns key generation's. -/
theorem romGame_evalDistEq (hK : K'.Reruns cut) (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F)
    (c : (RoSpec R₁ R₂).QueryCache) :
    romRunC (romGame cut K'.scheme main) c =ᵈ romRunC (romGame cut S main) c := by
  unfold romGame
  refine romRunC_bind_evalDistEq EvalDistEq.rfl fun zs _ ↦ ?_
  simp only [KeptKey.scheme, K'.keygen_eq, simulateQ_bind, simulateQ_map, bind_map_left,
    bind_assoc]
  refine romRunC_bind_evalDistEq EvalDistEq.rfl fun zd hzd ↦ ?_
  refine romRunC_bind_evalDistEq EvalDistEq.rfl fun zk hzk ↦ ?_
  have hkeys : zk.1 ∈ support (K'.rest zs.1 zd.1) :=
    mem_support_of_simulateQ _ _ _ (fst_mem_support_romRunC hzk)
  have hsk := K'.sign_eq zs.1 zd.1 zk.1 hkeys
  have hrerun : ∀ c', zd.2 ≤ c' →
      romRunC (simulateQ (hashW cut) (K'.rederive (K'.keep zs.1 zd.1))) c' = pure (zd.1, c') :=
    hK zs.1 zs.2 zd hzd
  rcases zk with ⟨⟨pk, sk⟩, ck⟩
  refine romRunC_bind_evalDistEq
    (K'.phase_evalDistEq cut _ zd.1 zd.2 hrerun sk hsk (main pk) ck
      (le_of_mem_support_run _ _ hzk)) fun _ _ ↦ EvalDistEq.rfl

/-- The success of the game against `K'.scheme` is that against `S`. -/
theorem prob_romExperiment_eq (hK : K'.Reruns cut)
    (main : PK → OracleComp (World R₁ R₂ + (Req →ₒ Resp)) F) :
    Pr{let r ← romExperiment cut K'.scheme main}[r.1 = true] =
      Pr{let r ← romExperiment cut S main}[r.1 = true] := by
  rw [prob_romExperiment, prob_romExperiment, StateT.run'_eq, StateT.run'_eq, prEvent_map,
    prEvent_map]
  exact (K'.romGame_evalDistEq cut hK main ∅).prEvent_eq _

/-- **The bound passes to the kept-key scheme**, which wins as often against every adversary. -/
theorem romBoundAdv (hK : K'.Reruns cut) {bits slack maxRequests : ℕ}
    (h : RomBoundAdv cut S bits slack maxRequests) :
    RomBoundAdv cut K'.scheme bits slack maxRequests := by
  intro q main hq hr
  rw [K'.prob_romExperiment_eq cut hK main]
  exact h q main hq hr

end KeptKey

end Common.TwoHash

end
