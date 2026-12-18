module

public import LeanVM.Pcs.Zk.Step.MerkleLog
public import VCVio.ProgramLogic.Relational.Basic
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# The real and the logged random-oracle run, a step of the oracles at a time

The Merkle-lazy step of leanPCS's zero knowledge (`merkleLazy_untilBad`) couples two runs of the
two random oracles `H` and `F`: the real run (`runR`, the oracles lazily sampled) and the logged
run (`runL`, the same with the log of the bad events `M1` and `M2`).

* `relTriple_support`, `relTriple_of_bad`, `relTriple_simulateQ_run_untilBad`: couplings
  (VCVio's `RelTriple`) that hold until the right side turns bad.
* `Planted`, `Pending`, `BadX`: the bad events with some leaves planted beside those the log
  records, for the tree of level `0`, whose leaves the Merkle-lazy world records only in `prove`.
* `CacheRel`: the relation between the caches. The real cache holds the digest of every leaf it
  hashed; the logged run's holds none at a pending leaf, one that is planted and not yet opened.
* `oracle_step`, `relTriple_embedZ`: a step of the oracles, and so every computation that calls
  coins, `H`, `π` and `π⁻¹` only, keeps the caches related and gives the same answer in both
  runs, until `H` is queried at a pending leaf, which is the bad event `M1`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-! ## Couplings -/

section Rel

variable {α β γ δ : Type}

/-- A coupling lives on the possible outputs of its two sides. -/
theorem relTriple_support {oa : ProbComp α} {ob : ProbComp β} {R : RelPost α β}
    (h : RelTriple oa ob R) :
    RelTriple oa ob fun a b ↦ R a b ∧ a ∈ support oa ∧ b ∈ support ob := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  exact relTriple_iff_relWP.2 ⟨c, (hc.and (ae_mem_support_prod c)).mono fun _ hz ↦ hz⟩

/-- Any left side beside a right side whose every output is bad. -/
theorem relTriple_of_bad {oa : ProbComp α} {ob : ProbComp β} {bad : β → Prop} {R : RelPost α β}
    (h : ∀ b ∈ support ob, bad b) : RelTriple oa ob fun a b ↦ bad b ∨ R a b :=
  relTriple_post_mono (relTriple_prod (P := fun _ ↦ True) (Q := bad) (fun _ _ ↦ trivial) h)
    fun _ _ h ↦ Or.inl h.2

/-- **Identical until bad, as a coupling.** Two implementations whose steps from related states
are coupled with equal answers and related states, or a bad state on the right, the bad states of
the right kept bad, simulate every computation with equal outputs and related states, or a bad
state on the right. -/
theorem relTriple_simulateQ_run_untilBad {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (rel : σ₁ → σ₂ → Prop) (bad : σ₂ → Prop)
    (hmono : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (himpl : ∀ t s₁ s₂, rel s₁ s₂ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      fun p₁ p₂ ↦ bad p₂.2 ∨ (p₁.1 = p₂.1 ∧ rel p₁.2 p₂.2))
    (oa : OracleComp spec α) (s₁ : σ₁) (s₂ : σ₂) (hs : rel s₁ s₂) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
      fun p₁ p₂ ↦ bad p₂.2 ∨ (p₁.1 = p₂.1 ∧ rel p₁.2 p₂.2) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x => simpa using Or.inr hs
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    refine relTriple_bind (himpl t s₁ s₂ hs) fun p₁ p₂ h ↦ ?_
    rcases h with hb | ⟨he, hr⟩
    · exact relTriple_of_bad
        (forall_mem_support_simulateQ_run_of_bad impl₂ bad hmono (oa p₂.1) hb)
    · rw [he]
      exact ih _ _ _ hr

end Rel

/-! ## The two runs -/

section Runs

variable {α β : Type}

/-- **The real run** of a computation of the game: the two random oracles lazily sampled, from a
state of the indifferentiability simulator and a cache. -/
noncomputable def runR (X : OracleComp LSpec α) (σ : RomSim) (c : RomCache) :
    ProbComp ((α × RomSim) × RomCache) :=
  ((simulateQ (lazyImpl plainBase) X).run σ).run c

/-- **The logged run** of a computation of the game: the two random oracles lazily sampled and
logged, from a state of the indifferentiability simulator, a cache and a log. -/
noncomputable def runL (X : OracleComp LSpec α) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ProbComp ((α × RomSim) × (RomCache × List LazyEvent)) :=
  ((simulateQ (lazyImpl loggedBase) X).run σ).run s

/-- The real run of a returned value. -/
theorem runR_pure (a : α) (σ : RomSim) (c : RomCache) :
    runR (pure a : OracleComp LSpec α) σ c = pure ((a, σ), c) := by
  simp [runR]

/-- The real run of a sequence. -/
theorem runR_bind (X : OracleComp LSpec α) (f : α → OracleComp LSpec β) (σ : RomSim)
    (c : RomCache) : runR (X >>= f) σ c = runR X σ c >>= fun z ↦ runR (f z.1.1) z.1.2 z.2 := by
  simp [runR, StateT.run_bind]

/-- The logged run of a returned value. -/
theorem runL_pure (a : α) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (pure a : OracleComp LSpec α) σ s = pure ((a, σ), s) := by
  simp [runL]

/-- The logged run of a sequence. -/
theorem runL_bind (X : OracleComp LSpec α) (f : α → OracleComp LSpec β) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    runL (X >>= f) σ s = runL X σ s >>= fun z ↦ runL (f z.1.1) z.1.2 z.2 := by
  simp [runL, StateT.run_bind]

/-- A computation of `ZSpec`, read among those of `LSpec`, runs over any base as the
indifferentiability simulator over the base's oracles. -/
theorem simulateQ_embedZ_run' {B : Type → Type} [Monad B] [LawfulMonad B] (base : RomBase B)
    (x : OracleComp ZSpec α) (σ : RomSim) :
    (simulateQ (lazyImpl base) (embedZ x)).run σ =
      simulateQ base.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (simulateQ toRSpec x)).run σ) := by
  induction x using OracleComp.inductionOn generalizing σ with
  | pure a => simp [embedZ]
  | query_bind t k ih =>
    simp only [embedZ, simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, lazyImpl, StateT.run_mk] at ih ⊢
    exact bind_congr fun p ↦ ih p.1 p.2

end Runs

/-! ## The bad events, the leaves of level `0` counted before they are recorded -/

/-- The bytes `data` are a leaf of a planted tree: of the leaves `e`, or of a tree the log
records. -/
def Planted (e : List Bytes) (log : List LazyEvent) (data : Bytes) : Prop :=
  data ∈ e ∨ ∃ event ∈ log, data ∈ event.leaves

/-- The bytes `data` are a planted leaf that is not opened. -/
def Pending (e : List Bytes) (log : List LazyEvent) (data : Bytes) : Prop :=
  Planted e log data ∧ LazyEvent.opened data ∉ log

/-- `M1` with the leaves `e` planted beside those the log records. -/
def M1X (e : List Bytes) (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed (hKey data) :: after ∧
    LazyEvent.opened data ∉ before ∧ Planted e log data

/-- `M2` with the leaves `e` planted beside those the log records. -/
def M2X (e : List Bytes) (log : List LazyEvent) : Prop :=
  ¬ (log.flatMap LazyEvent.leaves ++ e).Nodup

/-- **The bad event** with the leaves `e` planted beside those the log records. -/
def BadX (e : List Bytes) (log : List LazyEvent) : Prop := M1X e log ∨ M2X e log

/-- With no leaves planted beside the log's, the bad event is `M1` or `M2`. -/
theorem badX_nil (log : List LazyEvent) : BadX [] log ↔ M1 log ∨ M2 log := by
  simp [BadX, M1X, M2X, M1, M2, Planted]

/-- A planted leaf stays planted as the log and the planted leaves grow. -/
theorem Planted.mono {e e' : List Bytes} {log log' : List LazyEvent} {data : Bytes}
    (h : Planted e log data) (he : e ⊆ e') (hl : log ⊆ log') : Planted e' log' data := by
  rcases h with h | ⟨event, hev, h⟩
  · exact Or.inl (he h)
  · exact Or.inr ⟨event, hl hev, h⟩

/-- The bad event stays as the log grows and more leaves are planted. -/
theorem BadX.mono {e e' : List Bytes} {log log' : List LazyEvent} (h : BadX e log)
    (he : e.Sublist e') (hl : log <+: log') : BadX e' log' := by
  obtain ⟨ext, rfl⟩ := hl
  rcases h with ⟨data, before, after, rfl, hop, hpl⟩ | h
  · refine Or.inl ⟨data, before, after ++ ext, by simp, hop, hpl.mono he.subset ?_⟩
    exact List.subset_append_left _ _
  · refine Or.inr fun hnd ↦ h (hnd.sublist ?_)
    rw [List.flatMap_append, List.append_assoc]
    exact List.Sublist.append (List.Sublist.refl _) (he.trans (List.sublist_append_right _ _))

/-! ## The relation between the caches -/

/-- **The caches of the real and of the logged run agree off the pending leaves.** The answers of
`F` are the same; those of `H` are the same at every input that is not the input of the hash for
a pending leaf (`hKey`), and the logged run has none at the input for a pending leaf; the logged
run has an answer of `H` at the input for some bytes only where the log records a query there or
the bytes as an opened leaf; and every opened leaf was planted before it was opened. -/
structure CacheRel (e : List Bytes) (c : RomCache) (s : RomCache × List LazyEvent) : Prop where
  other : ∀ x, c (.inr x) = s.1 (.inr x)
  same : ∀ input, (∀ data, Pending e s.2 data → input ≠ hKey data) →
    c (.inl input) = s.1 (.inl input)
  hidden : ∀ data, Pending e s.2 data → s.1 (.inl (hKey data)) = none
  touched : ∀ data, s.1 (.inl (hKey data)) ≠ none →
    LazyEvent.hashed (hKey data) ∈ s.2 ∨ LazyEvent.opened data ∈ s.2
  opened : ∀ before after data, s.2 = before ++ LazyEvent.opened data :: after →
    ∃ event ∈ before, data ∈ event.leaves

/-- A list with one more element, cut at an element: the cut is at the last, or before it. -/
theorem append_singleton_eq_split {α : Type} {l before after : List α} {a b : α}
    (h : l ++ [a] = before ++ b :: after) :
    (after = [] ∧ a = b ∧ l = before) ∨
      ∃ after', after = after' ++ [a] ∧ l = before ++ b :: after' := by
  rcases List.eq_nil_or_concat after with rfl | ⟨after', z, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact Or.inl ⟨rfl, by simpa using h2, h1⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    obtain rfl : a = z := by simpa using h2
    exact Or.inr ⟨after', by simp, h1⟩

/-- A query of `H` changes no pending leaf. -/
theorem pending_append_hashed (e : List Bytes) (log : List LazyEvent) (d data : Bytes) :
    Pending e (log ++ [LazyEvent.hashed d]) data ↔ Pending e log data := by
  simp [Pending, Planted, LazyEvent.leaves]

/-- The opened leaves were planted before, after a query of `H` is logged. -/
theorem opened_append_hashed {log : List LazyEvent} {d : Bytes}
    (h : ∀ before after data, log = before ++ LazyEvent.opened data :: after →
      ∃ event ∈ before, data ∈ event.leaves) :
    ∀ before after data, log ++ [LazyEvent.hashed d] = before ++ LazyEvent.opened data :: after →
      ∃ event ∈ before, data ∈ event.leaves := by
  intro before after data heq
  rcases append_singleton_eq_split heq with ⟨-, h2, -⟩ | ⟨after', -, h1⟩
  · cases h2
  · exact h before after' data h1

/-- A query of `H` off the pending leaves that the caches answer keeps them related. -/
theorem CacheRel.hashed_hit {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) (input : Bytes) :
    CacheRel e c (s.1, s.2 ++ [LazyEvent.hashed input]) where
  other := hg.other
  same k hk := hg.same k fun d hd ↦ hk d ((pending_append_hashed e s.2 input d).mpr hd)
  hidden d hd := hg.hidden d (by rwa [pending_append_hashed] at hd)
  touched d hd := by
    rcases hg.touched d hd with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_left _ h)
  opened := opened_append_hashed hg.opened

/-- A fresh query of `H` off the pending leaves, answered alike, keeps the caches related. -/
theorem CacheRel.hashed_miss {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) {input : Bytes} (hn : ∀ data, Pending e s.2 data → input ≠ hKey data)
    (u : Common.DigestBytes320) :
    CacheRel e (c.cacheQuery (.inl input) u)
      (s.1.cacheQuery (.inl input) u, s.2 ++ [LazyEvent.hashed input]) where
  other x := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.other x
  same k hk := by
    by_cases hkk : k = input
    · subst hkk; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hkk),
        QueryCache.cacheQuery_of_ne _ _ (by simpa using hkk)]
      exact hg.same k fun d hd ↦ hk d ((pending_append_hashed e s.2 input d).mpr hd)
  hidden d hd := by
    rw [pending_append_hashed] at hd
    have hdd : hKey d ≠ input := fun h ↦ hn d hd h.symm
    show (s.1.cacheQuery (.inl input) u) (.inl (hKey d)) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hdd)]
    exact hg.hidden d hd
  touched d hd := by
    by_cases hdd : hKey d = input
    · subst hdd; exact Or.inl (by simp)
    · have hd' : s.1 (.inl (hKey d)) ≠ none := by
        rwa [show (s.1.cacheQuery (.inl input) u, s.2 ++ [LazyEvent.hashed input]).1
            (.inl (hKey d)) = s.1 (.inl (hKey d)) from
          QueryCache.cacheQuery_of_ne _ _ (by simpa using hdd)] at hd
      rcases hg.touched d hd' with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_left _ h)
  opened := opened_append_hashed hg.opened

/-- A fresh query of `F`, answered alike, keeps the caches related. -/
theorem CacheRel.fresh_other {e : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c s) (x : Common.KState320) (u : Common.KState320) :
    CacheRel e (c.cacheQuery (.inr x) u) (s.1.cacheQuery (.inr x) u, s.2) where
  other y := by
    by_cases hy : y = x
    · subst hy; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hy),
        QueryCache.cacheQuery_of_ne _ _ (by simpa using hy)]
      exact hg.other y
  same d hd := by
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp), QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.same d hd
  hidden d hd := by
    show (s.1.cacheQuery (.inr x) u) (.inl (hKey d)) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.hidden d hd
  touched d hd := by
    refine hg.touched d ?_
    rwa [show (s.1.cacheQuery (.inr x) u, s.2).1 (.inl (hKey d)) = s.1 (.inl (hKey d)) from
      QueryCache.cacheQuery_of_ne _ _ (by simp)] at hd
  opened := hg.opened

/-! ## A step of the two random oracles -/

section Step

variable {α β : Type}

/-- A coupling with the right side mapped. -/
theorem relTriple_map_right {oa : ProbComp α} {ob : ProbComp β} {γ : Type} {g : β → γ}
    {R : RelPost α γ} (h : RelTriple oa ob fun a b ↦ R a (g b)) : RelTriple oa (g <$> ob) R := by
  simpa using relTriple_map (f := id) (g := g) (R := R) h

/-- Two steps of a lazy random oracle at a point where the caches agree, coupled on the answer. -/
theorem relTriple_roStep {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] (t : ι) (c c' : hs.QueryCache)
    (h : c t = c' t) :
    RelTriple (Common.roStep t c) (Common.roStep t c') fun p q ↦ p.1 = q.1 ∧
      ((c t = some p.1 ∧ p.2 = c ∧ q.2 = c') ∨
        (c t = none ∧ p.2 = c.cacheQuery t p.1 ∧ q.2 = c'.cacheQuery t p.1)) := by
  cases hc : c t with
  | none =>
    rw [Common.roStep_of_none hc, Common.roStep_of_none (h ▸ hc)]
    refine relTriple_bind (relTriple_refl _) fun u u' huu ↦ ?_
    cases huu
    exact relTriple_pure_pure ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | some v =>
    rw [Common.roStep_of_some hc, Common.roStep_of_some (h ▸ hc)]
    exact relTriple_pure_pure ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- A step of the logged oracles: a step of the oracles, then the log. -/
theorem loggedBase_oracle_run (t : HFSpec.Domain) (s : RomCache × List LazyEvent) :
    (loggedBase.oracle t).run s =
      (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1 :=
  rfl

/-- A coin of the two random oracles leaves the cache. -/
theorem romImpl_coin_run (n : ℕ) (c : RomCache) :
    (HFS.romImpl (.inl n)).run c = (fun a ↦ (a, c)) <$> ($[0..n] : ProbComp _) := by
  show (unifFwdImpl HFS n).run c = _
  rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
  rfl

/-- **A step of the two random oracles keeps the caches related**, with the same answer, or the
log turns bad. -/
theorem oracle_step (e : List Bytes) (t : HFSpec.Domain) (c : RomCache)
    (s : RomCache × List LazyEvent) (hg : CacheRel e c s) :
    RelTriple ((HFS.romImpl t).run c) ((loggedBase.oracle t).run s)
      fun p₁ p₂ ↦ BadX e p₂.2.2 ∨ (p₁.1 = p₂.1 ∧ CacheRel e p₁.2 p₂.2) := by
  rw [loggedBase_oracle_run]
  refine relTriple_map_right ?_
  rcases t with n | data | x
  · rw [romImpl_coin_run, romImpl_coin_run]
    refine relTriple_map (relTriple_post_mono (relTriple_refl _) fun a b hab ↦ ?_)
    cases hab
    exact Or.inr ⟨rfl, by simpa [hashedEvent] using hg⟩
  · rw [Common.romImpl_inr_run, Common.romImpl_inr_run]
    by_cases hp : ∃ d, Pending e s.2 d ∧ data = hKey d
    · obtain ⟨d, hp, rfl⟩ := hp
      refine relTriple_post_mono (relTriple_true _ _) fun _ _ _ ↦ Or.inl ?_
      exact Or.inl ⟨d, s.2, [], rfl, hp.2, hp.1.mono (List.Subset.refl _)
        (List.subset_append_left _ _)⟩
    · replace hp : ∀ d, Pending e s.2 d → data ≠ hKey d := fun d hd h ↦ hp ⟨d, hd, h⟩
      refine relTriple_post_mono (relTriple_roStep _ c s.1 (hg.same data hp)) ?_
      rintro ⟨a, c₁⟩ ⟨b, c₂⟩ ⟨h1, h2 | h2⟩
      · obtain ⟨-, rfl, rfl⟩ := h2
        exact Or.inr ⟨h1, hg.hashed_hit data⟩
      · obtain ⟨-, h3, h4⟩ := h2
        dsimp only at h3 h4
        subst h3 h4
        exact Or.inr ⟨h1, hg.hashed_miss hp _⟩
  · rw [Common.romImpl_inr_run, Common.romImpl_inr_run]
    refine relTriple_post_mono (relTriple_roStep _ c s.1 (hg.other x)) ?_
    rintro ⟨a, c₁⟩ ⟨b, c₂⟩ ⟨h1, h2 | h2⟩
    · obtain ⟨-, rfl, rfl⟩ := h2
      exact Or.inr ⟨h1, by simpa [hashedEvent] using hg⟩
    · obtain ⟨-, h3, h4⟩ := h2
      dsimp only at h3 h4
      subst h3 h4
      exact Or.inr ⟨h1, by simpa [hashedEvent] using hg.fresh_other x _⟩

/-- **A computation of `ZSpec` runs alike in the two runs**, from related caches: the same value
and state of the simulator, the caches related, or the log turns bad. -/
theorem relTriple_embedZ (e : List Bytes) (X : OracleComp ZSpec α) (σ : RomSim) (c : RomCache)
    (s : RomCache × List LazyEvent) (hg : CacheRel e c s) :
    RelTriple (runR (embedZ X) σ c) (runL (embedZ X) σ s)
      fun z w ↦ BadX e w.2.2 ∨ (z.1 = w.1 ∧ CacheRel e z.2 w.2) := by
  unfold runR runL
  rw [simulateQ_embedZ_run', simulateQ_embedZ_run']
  refine relTriple_simulateQ_run_untilBad _ _ (CacheRel e) (fun s ↦ BadX e s.2)
    (fun t s hb z hz ↦ ?_) (oracle_step e) _ c s hg
  rw [loggedBase_oracle_run, support_map] at hz
  obtain ⟨r, -, rfl⟩ := hz
  exact hb.mono (List.Sublist.refl _) (List.prefix_append _ _)

end Step

end LeanPcs.Zk

end
