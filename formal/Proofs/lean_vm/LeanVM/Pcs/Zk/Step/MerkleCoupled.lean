module

public import LeanVM.Pcs.Zk.Step.MerkleRel
public import LeanVM.Pcs.Zk.Simulator
public import Common.RomComm

/-!
# The real and the Merkle-lazy game, coupled a step at a time

`Coupled e X Y pre post`: from caches that satisfy `pre`, the real run of `X` and the logged run
of `Y` are coupled so that the simulator's states are the same and `post` holds of the values and
the caches, or the log is bad with the leaves `e` planted. The rules:

* `Coupled.bind`, `Coupled.mono`, `Coupled.pure_pure`, `Coupled.right_step`, `Coupled.of_pre`,
  `Coupled.withInit`, `Coupled.of_support`: sequencing and consequence;
* `Coupled.ofZ`, `Coupled.frame`: a computation that calls coins, `H`, `π` and `π⁻¹` only (`IsZ`)
  is coupled with itself, and keeps every fact of the real cache and of the log that stays as
  they grow;
* `Coupled.coins`: the same coins on both sides, which leave the states;
* `CacheRel.note`, `CacheRel.program`: the logged run records planted leaves and programs `H` at an
  opened leaf, with the digest the real cache holds there;
* `Coupled.plantTree`: the real run hashes the leaves of a matrix while the logged run draws
  uniform digests (`uniformDigest_evalDistEq`): the same tree, unless two planted leaves are
  equal (`M2`) or a leaf was queried before (`M1`), which `CacheRel.plant_pre` reads off the log.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {α β γ δ : Type}

/-! ## Single calls in the logged run -/

/-- A call of `ZSpec` in the logged run: the indifferentiability simulator over the logged
oracles. -/
theorem runL_query_inl (t : ZSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (liftM (LSpec.query (.inl t))) σ s =
      (simulateQ loggedBase.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run σ)).run s := by
  simp [runL, lazyImpl]

/-- A programmed point in the logged run: written in the cache of `H` and logged as opened. -/
theorem runL_program (data : Bytes) (digest : Digest320) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    runL (lazyOps.program data digest) σ s =
      pure (((), σ), (s.1.cacheQuery (.inl (hKey data)) (digest320Equiv digest),
        s.2 ++ [LazyEvent.opened data])) := by
  simp [runL, lazyOps, lazyImpl, loggedBase]

/-- A record of planted leaves in the logged run: appended to the log. -/
theorem runL_note (leaves : List Bytes) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (lazyOps.note leaves) σ s = pure (((), σ), (s.1, s.2 ++ [LazyEvent.planted leaves])) := by
  simp [runL, lazyOps, lazyImpl, loggedBase]

/-- The log of the logged run only grows. -/
theorem runL_log_prefix (Y : OracleComp LSpec β) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ w ∈ support (runL Y σ s), s.2 <+: w.2.2 := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure b =>
    intro w hw
    simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact List.prefix_refl _
  | query_bind t k ih =>
    intro w hw
    rw [runL_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    refine List.IsPrefix.trans ?_ (ih _ _ _ w hw)
    rcases t with t | ⟨data, digest⟩ | leaves
    · have hz' : z ∈ support (runL (liftM (LSpec.query (.inl t))) σ s) := hz
      rw [runL_query_inl] at hz'
      exact forall_mem_support_simulateQ_run_of_bad loggedBase.oracle (fun s' ↦ s.2 <+: s'.2)
        (fun t s' hs' z hz ↦ by
          rw [loggedBase_oracle_run, support_map] at hz
          obtain ⟨r, -, rfl⟩ := hz
          exact hs'.trans (List.prefix_append _ _))
        _ (List.prefix_refl _) z hz'
    · have hz' : z ∈ support (runL (lazyOps.program data digest) σ s) := hz
      rw [runL_program, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.prefix_append _ _
    · have hz' : z ∈ support (runL (lazyOps.note leaves) σ s) := hz
      rw [runL_note, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact List.prefix_append _ _

/-! ## Computations of `ZSpec` -/

/-- **A computation of the game that makes calls of `ZSpec` only**: no programmed point, no
record. -/
def IsZ (X : OracleComp LSpec α) : Prop := ∃ Z : OracleComp ZSpec α, X = embedZ Z

/-- `embedZ` keeps `pure`. -/
theorem embedZ_pure (a : α) : embedZ (pure a : OracleComp ZSpec α) = pure a := by
  simp [embedZ]

/-- `embedZ` keeps `bind`. -/
theorem embedZ_bind (X : OracleComp ZSpec α) (f : α → OracleComp ZSpec β) :
    embedZ (X >>= f) = embedZ X >>= fun a ↦ embedZ (f a) := by
  simp [embedZ]

/-- The Merkle hash of the game is a call of `ZSpec`. -/
theorem lazyOps_hash : lazyOps.hash = fun data ↦ embedZ (callH data) := by
  funext data
  simp [lazyOps, embedZ, callH]

/-- The permutation of the game is a call of `ZSpec`. -/
theorem lazyOps_perm : lazyOps.perm = fun x ↦ embedZ (callPi x) := by
  funext x
  simp [lazyOps, embedZ, callPi]

/-- A computation of the statement's model, in the game, is one of `ZSpec`. -/
theorem lazyOps_lift (c : Rpm.Comp α) : lazyOps.lift c = embedZ (liftZ c) := by
  rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec) (n := OracleComp LSpec)
    (fun x ↦ embedZ x) embedZ_pure embedZ_bind]
  show c.interp askL = _
  congr 1
  funext q
  rcases q with n | x | y <;> simp [askL, askZ, embedZ]

/-- A returned value makes no call. -/
theorem IsZ.pure (a : α) : IsZ (Pure.pure a : OracleComp LSpec α) :=
  ⟨(Pure.pure a : OracleComp ZSpec α), (embedZ_pure a).symm⟩

/-- Computations of `ZSpec` in sequence. -/
theorem IsZ.bind {X : OracleComp LSpec α} {f : α → OracleComp LSpec β} (hX : IsZ X)
    (hf : ∀ a, IsZ (f a)) : IsZ (X >>= f) := by
  obtain ⟨Z, rfl⟩ := hX
  choose g hg using hf
  exact ⟨Z >>= g, by rw [embedZ_bind]; exact bind_congr hg⟩

/-- A computation of `ZSpec`, its value mapped. -/
theorem IsZ.map {X : OracleComp LSpec α} (hX : IsZ X) (f : α → β) : IsZ (f <$> X) := by
  rw [map_eq_bind_pure_comp]
  exact hX.bind fun a ↦ IsZ.pure _

/-- Computations of `ZSpec` over a list. -/
theorem IsZ.mapM {ι : Type} {f : ι → OracleComp LSpec α} (l : List ι) (hf : ∀ i, IsZ (f i)) :
    IsZ (l.mapM f) := by
  induction l with
  | nil => simpa using IsZ.pure _
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (hf i).bind fun a ↦ ih.bind fun as ↦ IsZ.pure _

/-- The Merkle hash is a computation of `ZSpec`. -/
theorem isZ_hash (data : Bytes) : IsZ (lazyOps.hash data) := ⟨callH data, by rw [lazyOps_hash]⟩

/-- The permutation is a computation of `ZSpec`. -/
theorem isZ_perm (x : KeccakState) : IsZ (lazyOps.perm x) := ⟨callPi x, by rw [lazyOps_perm]⟩

/-- A computation of the statement's model is one of `ZSpec`. -/
theorem isZ_lift (c : Rpm.Comp α) : IsZ (lazyOps.lift c) := ⟨liftZ c, lazyOps_lift c⟩

/-- The real run of a computation of `ZSpec` only adds answers to the cache. -/
theorem runR_cache_le {X : OracleComp LSpec α} (hX : IsZ X) (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runR X σ c), c ≤ z.2 := by
  obtain ⟨Z, rfl⟩ := hX
  intro z hz
  rw [runR, simulateQ_embedZ_run] at hz
  exact Common.le_of_mem_support_run _ c hz

/-! ## Coupled computations -/

/-- **Two computations of the game are coupled**: from every state of the simulator and caches
that satisfy `pre`, the real run of `X` and the logged run of `Y` are coupled so that the states
of the simulator are the same and the values and the caches satisfy `post`, or the log is bad
with the leaves `e` planted. -/
def Coupled (e : List Bytes) (X : OracleComp LSpec α) (Y : OracleComp LSpec β)
    (pre : RomCache → RomCache × List LazyEvent → Prop)
    (post : α → β → RomCache → RomCache × List LazyEvent → Prop) : Prop :=
  ∀ σ c s, pre c s → RelTriple (runR X σ c) (runL Y σ s)
    fun z w ↦ BadX e w.2.2 ∨ (z.1.2 = w.1.2 ∧ post z.1.1 w.1.1 z.2 w.2)

/-- A computation keeps a bad log bad, the planted leaves going from `e` to `e'`. -/
def BadKeeps (e e' : List Bytes) (Y : OracleComp LSpec β) : Prop :=
  ∀ σ s, BadX e s.2 → ∀ w ∈ support (runL Y σ s), BadX e' w.2.2

/-- Every computation keeps a bad log bad, with the same planted leaves or more. -/
theorem badKeeps {e e' : List Bytes} (he : e.Sublist e') (Y : OracleComp LSpec β) :
    BadKeeps e e' Y :=
  fun σ s hb w hw ↦ hb.mono he (runL_log_prefix Y σ s w hw)

/-- Computations that keep a bad log bad, in sequence. -/
theorem BadKeeps.bind {e e₁ e₂ : List Bytes} {Y : OracleComp LSpec β}
    {g : β → OracleComp LSpec δ} (h₁ : BadKeeps e e₁ Y) (h₂ : ∀ b, BadKeeps e₁ e₂ (g b)) :
    BadKeeps e e₂ (Y >>= g) := by
  intro σ s hb w hw
  rw [runL_bind, mem_support_bind_iff] at hw
  obtain ⟨z, hz, hw⟩ := hw
  exact h₂ _ _ _ (h₁ σ s hb z hz) w hw

/-- A value of the logged run of a computation is one the computation can return. -/
theorem runL_output_mem (Y : OracleComp LSpec β) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ w ∈ support (runL Y σ s), w.1.1 ∈ support Y := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure b =>
    intro w hw
    simp only [runL_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp
  | query_bind t k ih =>
    intro w hw
    rw [runL_bind, mem_support_bind_iff] at hw
    obtain ⟨z, -, hw⟩ := hw
    rw [mem_support_bind_iff]
    exact ⟨z.1.1, by simp, ih _ _ _ w hw⟩

namespace Coupled

variable {e e₁ e₂ : List Bytes} {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
  {pre pre' : RomCache → RomCache × List LazyEvent → Prop}
  {post post' : α → β → RomCache → RomCache × List LazyEvent → Prop}

/-- **Sequencing.** The first computations coupled until the log is bad with `e₁` planted, the
next ones from every pair of values, and the logged run's next computation keeping such a log bad
with `e₂` planted. -/
theorem bind {f : α → OracleComp LSpec γ} {g : β → OracleComp LSpec δ}
    {mid : α → β → RomCache → RomCache × List LazyEvent → Prop}
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h₁ : Coupled e₁ X Y pre mid) (h₂ : ∀ a b, Coupled e₂ (f a) (g b) (mid a b) post)
    (hbad : ∀ b, BadKeeps e₁ e₂ (g b)) : Coupled e₂ (X >>= f) (Y >>= g) pre post := by
  intro σ c s hpre
  rw [runR_bind, runL_bind]
  refine relTriple_bind (h₁ σ c s hpre) fun z w h ↦ ?_
  rcases h with hb | ⟨hσ, hmid⟩
  · exact relTriple_of_bad (hbad _ _ _ hb)
  · rw [hσ]
    exact h₂ _ _ _ _ _ hmid

/-- `bind` with the same planted leaves. -/
theorem bind' {f : α → OracleComp LSpec γ} {g : β → OracleComp LSpec δ}
    {mid : α → β → RomCache → RomCache × List LazyEvent → Prop}
    {post : γ → δ → RomCache → RomCache × List LazyEvent → Prop}
    (h₁ : Coupled e X Y pre mid) (h₂ : ∀ a b, Coupled e (f a) (g b) (mid a b) post) :
    Coupled e (X >>= f) (Y >>= g) pre post :=
  bind h₁ h₂ fun b ↦ badKeeps (List.Sublist.refl _) (g b)

/-- A weaker precondition and a stronger postcondition. -/
theorem mono (h : Coupled e X Y pre post) (hpre : ∀ c s, pre' c s → pre c s)
    (hpost : ∀ a b c s, post a b c s → post' a b c s) : Coupled e X Y pre' post' :=
  fun σ c s hp ↦ relTriple_post_mono (h σ c s (hpre c s hp)) fun _ _ h ↦
    h.imp id fun h ↦ ⟨h.1, hpost _ _ _ _ h.2⟩

/-- The first states named. -/
theorem withInit (h : ∀ c₀ s₀, pre c₀ s₀ → Coupled e X Y (fun c s ↦ c = c₀ ∧ s = s₀) post) :
    Coupled e X Y pre post :=
  fun σ c s hp ↦ h c s hp σ c s ⟨rfl, rfl⟩

/-- Two returned values. -/
theorem pure_pure {a : α} {b : β} (h : ∀ c s, pre c s → post a b c s) :
    Coupled e (pure a) (pure b) pre post := by
  intro σ c s hp
  rw [runR_pure, runL_pure]
  exact relTriple_pure_pure (Or.inr ⟨rfl, h c s hp⟩)

/-- A step of the logged run alone that only changes the cache and the log. -/
theorem right_step {a : α} {b : β}
    {f : RomCache × List LazyEvent → RomCache × List LazyEvent}
    (hY : ∀ σ s, runL Y σ s = Pure.pure ((b, σ), f s))
    (h : ∀ c s, pre c s → BadX e (f s).2 ∨ post a b c (f s)) :
    Coupled e (Pure.pure a) Y pre post := by
  intro σ c s hp
  rw [runR_pure, hY]
  exact relTriple_pure_pure ((h c s hp).imp id fun h ↦ ⟨rfl, h⟩)

/-- **A computation of `ZSpec` is coupled with itself**: the same value, the caches related. -/
theorem ofZ {X : OracleComp LSpec α} (hX : IsZ X) (e : List Bytes) :
    Coupled e X X (CacheRel e) fun a b c s ↦ a = b ∧ CacheRel e c s := by
  obtain ⟨Z, rfl⟩ := hX
  intro σ c s hg
  refine relTriple_post_mono (relTriple_embedZ e Z σ c s hg) fun z w h ↦ h.imp id fun h ↦ ?_
  exact ⟨congrArg Prod.snd h.1, congrArg Prod.fst h.1, h.2⟩

/-- **The frame rule**: beside a computation of `ZSpec`, a fact of the real cache and of the log
that stays as they grow is kept. -/
theorem frame (hX : IsZ X) {I : RomCache → List LazyEvent → Prop}
    (hI : ∀ c c' l l', c ≤ c' → l <+: l' → I c l → I c' l') (h : Coupled e X Y pre post) :
    Coupled e X Y (fun c s ↦ pre c s ∧ I c s.2) fun a b c s ↦ post a b c s ∧ I c s.2 := by
  intro σ c s hp
  refine relTriple_post_mono (relTriple_support (h σ c s hp.1)) fun z w h ↦ ?_
  obtain ⟨hR, hz, hw⟩ := h
  exact hR.imp id fun h ↦ ⟨h.1, h.2, hI _ _ _ _ (runR_cache_le hX σ c z hz)
    (runL_log_prefix Y σ s w hw) hp.2⟩

/-- The value of the logged side is one its computation can return. -/
theorem of_support (h : Coupled e X Y pre post) :
    Coupled e X Y pre fun a b c s ↦ post a b c s ∧ b ∈ support Y := by
  intro σ c s hp
  refine relTriple_post_mono (relTriple_support (h σ c s hp)) fun z w h ↦ ?_
  obtain ⟨hR, -, hw⟩ := h
  exact hR.imp id fun h ↦ ⟨h.1, h.2, runL_output_mem Y σ s w hw⟩

end Coupled

/-- A list a `mapM` can return has the length of its list. -/
theorem length_of_mem_support_mapM {ι : Type} {spec : OracleSpec.{0, 0} ι} {κ : Type}
    (f : κ → OracleComp spec β) : ∀ (l : List κ), ∀ r ∈ support (l.mapM f), r.length = l.length
  | [], r, hr => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  | a :: l, r, hr => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨b, -, bs, hbs, rfl⟩ := hr
    simp [length_of_mem_support_mapM f l bs hbs]

/-! ## Coins -/

/-- A coin in the logged run leaves the states. -/
theorem runL_coin (n : ℕ) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (askL (.coin n)) σ s = (fun a ↦ ((a, σ), s)) <$> ($[0..n] : ProbComp _) := by
  show runL (liftM (LSpec.query (.inl (.inl n)))) σ s = _
  rw [runL_query_inl]
  have h : (liftM (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) :
      OracleComp HFSpec (Fin (n + 1))) =
      liftM (HFSpec.query (.inl n)) := rfl
  simp only [toRSpec, Common.advImpl2, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, h, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    simulateQ_map, StateT.run_map]
  rw [loggedBase_oracle_run, romImpl_coin_run]
  simp [hashedEvent]

/-- Coins that start with a query, in the game. -/
theorem lift_liftCoins_query (n : ℕ) (k : Fin (n + 1) → Rpm.Coins α) :
    lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
      askL (.coin n) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
  simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
    Rpm.Free.interp_bind, Rpm.Free.interp_ask]

/-- Coins leave the states of the real run. -/
theorem runR_liftCoins (c : Rpm.Coins α) (σ : RomSim) (ch : RomCache) :
    runR (lazyOps.lift (Rpm.liftCoins c)) σ ch = (fun a ↦ ((a, σ), ch)) <$> c.toProbComp := by
  induction c with
  | pure a => simp [lazyOps, Rpm.liftCoins, runR]
  | query n k ih =>
    rw [lift_liftCoins_query, runR_bind, Rpm.Coins.toProbComp_query, map_bind]
    rw [show runR (askL (.coin n)) σ ch = (fun a ↦ ((a, σ), ch)) <$> ($[0..n] : ProbComp _) from
      simulateQ_coin_run n σ ch, bind_map_left]
    exact bind_congr fun i ↦ ih i

/-- Coins leave the states of the logged run. -/
theorem runL_liftCoins (c : Rpm.Coins α) (σ : RomSim) (s : RomCache × List LazyEvent) :
    runL (lazyOps.lift (Rpm.liftCoins c)) σ s = (fun a ↦ ((a, σ), s)) <$> c.toProbComp := by
  induction c with
  | pure a => simp [lazyOps, Rpm.liftCoins, runL]
  | query n k ih =>
    rw [lift_liftCoins_query, runL_bind, Rpm.Coins.toProbComp_query, map_bind, runL_coin,
      bind_map_left]
    exact bind_congr fun i ↦ ih i

/-- **The same coins on both sides**: the same value, one the coins can give, the caches as they
were. -/
theorem Coupled.coins (c : Rpm.Coins α) (e : List Bytes)
    (pre : RomCache → RomCache × List LazyEvent → Prop) :
    Coupled e (lazyOps.lift (Rpm.liftCoins c)) (lazyOps.lift (Rpm.liftCoins c)) pre
      fun a b ch s ↦ a = b ∧ a ∈ support c.toProbComp ∧ pre ch s := by
  intro σ ch s hp
  rw [runR_liftCoins, runL_liftCoins]
  refine relTriple_map (relTriple_refl_of_mem_support _ fun a ha ↦ ?_)
  exact Or.inr ⟨rfl, rfl, ha, hp⟩

/-! ## Recording a planted tree -/

/-- The pending leaves once the leaves `L` are recorded are those with `L` planted. -/
theorem pending_note (L : List Bytes) (log : List LazyEvent) (d : Bytes) :
    Pending [] (log ++ [LazyEvent.planted L]) d ↔ Pending L log d := by
  simp only [Pending, Planted, List.not_mem_nil, false_or, List.mem_append, List.mem_cons,
    reduceCtorEq, or_false]
  constructor
  · rintro ⟨⟨event, hev | rfl, hd⟩, ho⟩
    · exact ⟨Or.inr ⟨event, hev, hd⟩, ho⟩
    · exact ⟨Or.inl hd, ho⟩
  · rintro ⟨hd | ⟨event, hev, hd⟩, ho⟩
    · exact ⟨⟨_, Or.inr rfl, hd⟩, ho⟩
    · exact ⟨⟨event, Or.inl hev, hd⟩, ho⟩

/-- The bad event with the leaves `L` planted is the bad event once they are recorded. -/
theorem BadX.note {L : List Bytes} {log : List LazyEvent} (h : BadX L log) :
    BadX [] (log ++ [LazyEvent.planted L]) := by
  rcases h with ⟨data, before, after, rfl, hop, hpl⟩ | h
  · refine Or.inl ⟨data, before, after ++ [LazyEvent.planted L], by simp, hop, ?_⟩
    rcases hpl with hd | ⟨event, hev, hd⟩
    · exact Or.inr ⟨LazyEvent.planted L, by simp, hd⟩
    · exact Or.inr ⟨event, List.mem_append_left _ hev, hd⟩
  · refine Or.inr fun hnd ↦ h ?_
    simpa [LazyEvent.leaves] using hnd

/-- The opened leaves were planted before, after an event that opens none is logged. -/
theorem opened_append_of_ne {log : List LazyEvent} {event : LazyEvent}
    (hne : ∀ d, LazyEvent.opened d ≠ event)
    (h : ∀ before after data, log = before ++ LazyEvent.opened data :: after →
      ∃ event ∈ before, data ∈ event.leaves) :
    ∀ before after data, log ++ [event] = before ++ LazyEvent.opened data :: after →
      ∃ event ∈ before, data ∈ event.leaves := by
  intro before after data heq
  rcases append_singleton_eq_split heq with ⟨-, h2, -⟩ | ⟨after', -, h1⟩
  · exact absurd h2.symm (hne data)
  · exact h before after' data h1

/-- The caches stay related when the planted leaves `L` are recorded. -/
theorem CacheRel.note {L : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel L c s) : CacheRel [] c (s.1, s.2 ++ [LazyEvent.planted L]) where
  other := hg.other
  same k hk := hg.same k fun d hd ↦ hk d ((pending_note L s.2 d).mpr hd)
  hidden d hd := hg.hidden d (by rwa [pending_note] at hd)
  touched d hd := by
    rcases hg.touched d hd with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_left _ h)
  opened := opened_append_of_ne (by simp) hg.opened

/-! ## Opening a leaf -/

/-- The pending leaves after a leaf is opened: the others. -/
theorem pending_append_opened (e : List Bytes) (log : List LazyEvent) (d data : Bytes) :
    Pending e (log ++ [LazyEvent.opened d]) data ↔ Pending e log data ∧ data ≠ d := by
  simp only [Pending, Planted, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    LazyEvent.opened.injEq, not_or]
  constructor
  · rintro ⟨hd | ⟨event, hev | rfl, hd⟩, ho, hne⟩
    · exact ⟨⟨Or.inl hd, ho⟩, hne⟩
    · exact ⟨⟨Or.inr ⟨event, hev, hd⟩, ho⟩, hne⟩
    · simp [LazyEvent.leaves] at hd
  · rintro ⟨⟨hd | ⟨event, hev, hd⟩, ho⟩, hne⟩
    · exact ⟨Or.inl hd, ho, hne⟩
    · exact ⟨Or.inr ⟨event, Or.inl hev, hd⟩, ho, hne⟩

/-- **Programming `H` at an opened leaf keeps the caches related**: the leaf was planted and the
real cache holds its digest. -/
theorem CacheRel.program {c : RomCache} {s : RomCache × List LazyEvent} (hg : CacheRel [] c s)
    {data : Bytes} {u : Common.DigestBytes320} (hc : c (.inl (hKey data)) = some u)
    (hpl : ∃ event ∈ s.2, data ∈ event.leaves) :
    CacheRel [] c (s.1.cacheQuery (.inl (hKey data)) u, s.2 ++ [LazyEvent.opened data]) where
  other x := by
    show c (.inr x) = (s.1.cacheQuery (.inl (hKey data)) u) (.inr x)
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact hg.other x
  same k hk := by
    show c (.inl k) = (s.1.cacheQuery (.inl (hKey data)) u) (.inl k)
    by_cases hkk : k = hKey data
    · subst hkk
      rw [QueryCache.cacheQuery_self, hc]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hkk)]
      refine hg.same k fun d hd hkd ↦ ?_
      by_cases hdd : d = data
      · exact hkk (hdd ▸ hkd)
      · exact hk d ((pending_append_opened [] s.2 data d).mpr ⟨hd, hdd⟩) hkd
  hidden d hd := by
    rw [pending_append_opened] at hd
    show (s.1.cacheQuery (.inl (hKey data)) u) (.inl (hKey d)) = none
    rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hd.2)]
    exact hg.hidden d hd.1
  touched d hd := by
    by_cases hdd : d = data
    · subst hdd; exact Or.inr (by simp)
    · have hd' : s.1 (.inl (hKey d)) ≠ none := by
        rwa [show (s.1.cacheQuery (.inl (hKey data)) u, s.2 ++ [LazyEvent.opened data]).1
            (.inl (hKey d)) = s.1 (.inl (hKey d)) from
          QueryCache.cacheQuery_of_ne _ _ (by simpa using hdd)] at hd
      rcases hg.touched d hd' with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_left _ h)
  opened before after d heq := by
    rcases append_singleton_eq_split heq with ⟨-, h2, h3⟩ | ⟨after', -, h1⟩
    · obtain rfl : data = d := by simpa using h2
      exact h3 ▸ hpl
    · exact hg.opened before after' d h1

/-! ## Planting a tree -/

/-- **Before a tree is planted on the leaves `L`**, the log is bad with `L` planted, or the
caches are related with `L` planted, the leaves of `L` are distinct and pending, and the real
cache has no answer at them. -/
theorem CacheRel.plant_pre {L : List Bytes} {c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel [] c s) :
    BadX L s.2 ∨
      (CacheRel L c s ∧ (∀ d ∈ L, Pending L s.2 d ∧ c (.inl (hKey d)) = none) ∧ L.Nodup) := by
  by_cases hb : BadX L s.2
  · exact Or.inl hb
  refine Or.inr ?_
  have hnd : (s.2.flatMap LazyEvent.leaves ++ L).Nodup := by
    by_contra h
    exact hb (Or.inr h)
  have hnp : ∀ d ∈ L, ¬ ∃ event ∈ s.2, d ∈ event.leaves := by
    rintro d hd ⟨event, hev, hde⟩
    exact (List.nodup_append.mp hnd).2.2 d (List.mem_flatMap.mpr ⟨event, hev, hde⟩) d hd rfl
  have hno : ∀ d ∈ L, LazyEvent.opened d ∉ s.2 := by
    intro d hd hmem
    obtain ⟨before, after, heq⟩ := List.append_of_mem hmem
    obtain ⟨event, hev, hde⟩ := hg.opened before after d heq
    exact hnp d hd ⟨event, heq ▸ List.mem_append_left _ hev, hde⟩
  have hnh : ∀ d ∈ L, LazyEvent.hashed (hKey d) ∉ s.2 := by
    intro d hd hmem
    obtain ⟨before, after, heq⟩ := List.append_of_mem hmem
    exact hb (Or.inl ⟨d, before, after, heq, fun h ↦ hno d hd (heq ▸ List.mem_append_left _ h),
      Or.inl hd⟩)
  have hcl : ∀ d ∈ L, s.1 (.inl (hKey d)) = none := by
    intro d hd
    by_contra h
    rcases hg.touched d h with h | h
    · exact hnh d hd h
    · exact hno d hd h
  have hc : ∀ d ∈ L, c (.inl (hKey d)) = none := by
    intro d hd
    rw [hg.same (hKey d) fun x hp hx ↦ ?_]
    · exact hcl d hd
    · have hxd : x = d := (hKey_injective hx).symm
      subst hxd
      rcases hp.1 with h | h
      · simp at h
      · exact hnp x hd h
  refine ⟨⟨hg.other, fun k hk ↦ hg.same k fun x hp ↦ hk x ⟨hp.1.mono (List.nil_subset _)
    (List.Subset.refl _), hp.2⟩, fun d hd ↦ ?_, hg.touched, hg.opened⟩,
    fun d hd ↦ ⟨⟨Or.inl hd, hno d hd⟩, hc d hd⟩, hnd.sublist (List.sublist_append_right _ _)⟩
  by_cases hdl : d ∈ L
  · exact hcl d hdl
  · refine hg.hidden d ⟨?_, hd.2⟩
    rcases hd.1 with h | h
    · exact absurd h hdl
    · exact Or.inr h

/-- `UInt64.ofNat ∘ Fin.val` enumerates the lanes. -/
theorem uInt64_ofNat_bijective :
    Function.Bijective fun i : Fin (2 ^ 64 - 1 + 1) ↦ UInt64.ofNat i.val := by
  constructor
  · intro i j h
    have hi : i.val < 2 ^ 64 := by have := i.isLt; omega
    have hj : j.val < 2 ^ 64 := by have := j.isLt; omega
    have h' := congrArg UInt64.toNat h
    simp only [UInt64.toNat_ofNat'] at h'
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h')
  · intro x
    exact ⟨⟨x.toNat, by have := x.toNat_lt; omega⟩, by simp⟩

/-- The five draws of a uniform digest. -/
abbrev DigestDraws : Type :=
  Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) × Fin (2 ^ 64 - 1 + 1) ×
    Fin (2 ^ 64 - 1 + 1)

/-- The digest of five draws. -/
def digestOfDraws (r : DigestDraws) : Digest320 :=
  #v[UInt64.ofNat r.1.val, UInt64.ofNat r.2.1.val, UInt64.ofNat r.2.2.1.val,
    UInt64.ofNat r.2.2.2.1.val, UInt64.ofNat r.2.2.2.2.val]

/-- Five draws make each digest once. -/
theorem digestOfDraws_bijective : Function.Bijective digestOfDraws := by
  constructor
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    have h' := congrArg Vector.toList h
    simp only [digestOfDraws, Vector.toList_mk, List.cons.injEq, and_true] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    rw [uInt64_ofNat_bijective.injective h1, uInt64_ofNat_bijective.injective h2,
      uInt64_ofNat_bijective.injective h3, uInt64_ofNat_bijective.injective h4,
      uInt64_ofNat_bijective.injective h5]
  · intro x
    obtain ⟨a, ha⟩ := uInt64_ofNat_bijective.surjective x[0]
    obtain ⟨b, hb⟩ := uInt64_ofNat_bijective.surjective x[1]
    obtain ⟨c, hc⟩ := uInt64_ofNat_bijective.surjective x[2]
    obtain ⟨d, hd⟩ := uInt64_ofNat_bijective.surjective x[3]
    obtain ⟨e, he⟩ := uInt64_ofNat_bijective.surjective x[4]
    refine ⟨(a, b, c, d, e), Vector.ext fun i hi ↦ ?_⟩
    simp only at ha hb hc hd he
    interval_cases i <;> simp [digestOfDraws, ha, hb, hc, hd, he]

/-- `uniformDigest` draws five times, then makes the digest. -/
theorem toProbComp_uniformDigest :
    uniformDigest.toProbComp =
      (do
        let a ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let b ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let c ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let d ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        let e ← ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _)
        pure (digestOfDraws (a, b, c, d, e))) := by
  simp only [uniformDigest, uniformLane, Rpm.Coins.toProbComp, Rpm.Free.bind_def,
    Rpm.Free.interp_bind, Rpm.Free.interp_map, bind_map_left]
  rfl

/-- A uniform draw, then a second one of any distribution that is uniform, are a uniform pair. -/
theorem evalDistEq_pair_uniform {α β : Type} [SampleableType α] [SampleableType β]
    (X : ProbComp β) (hX : X =ᵈ ($ᵗ β : ProbComp β)) :
    (do let a ← ($ᵗ α : ProbComp α); let b ← X; pure (a, b)) =ᵈ
      ($ᵗ (α × β) : ProbComp (α × β)) :=
  (EvalDistEq.bind_right ($ᵗ α) fun a ↦ hX.bind_left fun b ↦ (pure (a, b) : ProbComp _)).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := Prod.mk)
      ⟨fun _ _ h ↦ Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h), fun x ↦ ⟨x, rfl⟩⟩)

/-- A uniform digest of bytes, read on lanes, is `uniformDigest`. -/
theorem uniformDigest_evalDistEq :
    (digest320Equiv.symm <$> ($ᵗ Common.DigestBytes320) : ProbComp Digest320) =ᵈ
      uniformDigest.toProbComp := by
  have h1 : ($ᵗ Fin (2 ^ 64 - 1 + 1) : ProbComp _) =ᵈ $ᵗ Fin (2 ^ 64 - 1 + 1) := EvalDistEq.refl _
  have h2 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h1
  have h3 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h2
  have h4 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h3
  have h5 := evalDistEq_pair_uniform (α := Fin (2 ^ 64 - 1 + 1)) _ h4
  have hdraws : uniformDigest.toProbComp =ᵈ
      (digestOfDraws <$> ($ᵗ DigestDraws : ProbComp DigestDraws)) := by
    rw [toProbComp_uniformDigest]
    have h := h5.map digestOfDraws
    simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using h
  refine EvalDistEq.trans ?_ hdraws.symm
  refine evalDistEq_of_forall_prEvent_eq_output fun d ↦ ?_
  have hcard : Nat.card DigestDraws = Nat.card Common.DigestBytes320 :=
    (Nat.card_congr (Equiv.ofBijective _ digestOfDraws_bijective)).trans
      (Nat.card_congr digest320Equiv)
  obtain ⟨r, rfl⟩ := digestOfDraws_bijective.surjective d
  have hl : Pr{let u ← $ᵗ Common.DigestBytes320}[digest320Equiv.symm u = digestOfDraws r] =
      Pr{let u ← $ᵗ Common.DigestBytes320}[u = digest320Equiv (digestOfDraws r)] :=
    prEvent_congr _ _ _ fun u ↦ ⟨fun h ↦ by rw [← h, digest320Equiv.apply_symm_apply],
      fun h ↦ by rw [h, digest320Equiv.symm_apply_apply]⟩
  have hr : Pr{let x ← $ᵗ DigestDraws}[digestOfDraws x = digestOfDraws r] =
      Pr{let x ← $ᵗ DigestDraws}[x = r] :=
    prEvent_congr _ _ _ fun x ↦ ⟨fun h ↦ digestOfDraws_bijective.injective h, fun h ↦ by rw [h]⟩
  rw [prEvent_map, prEvent_map, hl, hr, SampleableType.prEvent_uniformSample_eq_singleton_natCard,
    SampleableType.prEvent_uniformSample_eq_singleton_natCard, hcard]

/-- The Merkle hash in the real run: a step of the random oracle `H` at the input of the hash
for the data, read on lanes. -/
theorem runR_hash (data : Bytes) (σ : RomSim) (c : RomCache) :
    runR (lazyOps.hash data) σ c =
      (fun r ↦ ((digest320Equiv.symm r.1, σ), r.2)) <$>
        Common.roStep (hs := HFS) (.inl (hKey data)) c := by
  rw [← Common.romImpl_inr_run]
  simp [runR, lazyOps, lazyImpl, plainBase, toRSpec, Common.advImpl2]

/-- **A fresh leaf hashed beside a uniform digest**: the same digest, which the real cache now
holds at the leaf, the logged run's states as they were. -/
theorem Coupled.plantLeaf (e : List Bytes) (data : Bytes) (c₀ : RomCache)
    (s₀ : RomCache × List LazyEvent) (hc : c₀ (.inl (hKey data)) = none) :
    Coupled e (lazyOps.hash data) (lazyOps.lift (Rpm.liftCoins uniformDigest))
      (fun c s ↦ c = c₀ ∧ s = s₀)
      fun d d' c s ↦ d = d' ∧ c = c₀.cacheQuery (.inl (hKey data)) (digest320Equiv d) ∧
        s = s₀ := by
  rintro σ c s ⟨rfl, rfl⟩
  rw [runR_hash, runL_liftCoins, Common.roStep_of_none hc]
  simp only [map_bind, map_pure]
  have e : ∀ X : ProbComp Common.DigestBytes320, (X >>= fun u ↦
      (pure ((digest320Equiv.symm u, σ), c.cacheQuery (.inl (hKey data)) u) :
        ProbComp ((Digest320 × RomSim) × RomCache))) =
      (fun d ↦ ((d, σ), c.cacheQuery (.inl (hKey data)) (digest320Equiv d))) <$>
        (digest320Equiv.symm <$> X) := by
    intro X
    simp [digest320Equiv.apply_symm_apply, map_eq_bind_pure_comp]
  change RelTriple (($ᵗ Common.DigestBytes320) >>= fun u ↦
    (pure ((digest320Equiv.symm u, σ), c.cacheQuery (.inl (hKey data)) u) :
      ProbComp ((Digest320 × RomSim) × RomCache))) _ _
  rw [e]
  refine relTriple_map (relTriple_post_mono
    (relTriple_eqRel_of_evalDistEq uniformDigest_evalDistEq) fun a b hab ↦ ?_)
  cases hab
  exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- A fact of the first caches, for the rest of the proof. -/
theorem Coupled.of_pre {e : List Bytes} {X : OracleComp LSpec α} {Y : OracleComp LSpec β}
    {pre : RomCache → RomCache × List LazyEvent → Prop}
    {post : α → β → RomCache → RomCache × List LazyEvent → Prop} {P : Prop}
    (h : ∀ c s, pre c s → P) (h' : P → Coupled e X Y pre post) : Coupled e X Y pre post :=
  fun σ c s hp ↦ h' (h c s hp) σ c s hp

/-- **Fresh distinct leaves hashed beside uniform digests**: the same digests, which the real
cache now holds at the leaves, its other answers and the logged run's states as they were. -/
theorem Coupled.plantLeaves (e : List Bytes) (leaf : ℕ → Bytes) :
    ∀ (is : List ℕ) (c₀ : RomCache) (s₀ : RomCache × List LazyEvent),
      (∀ i ∈ is, c₀ (.inl (hKey (leaf i))) = none) → (is.map leaf).Nodup →
      Coupled e (is.mapM fun i ↦ lazyOps.hash (leaf i))
        (is.mapM fun _ ↦ lazyOps.lift (Rpm.liftCoins uniformDigest))
        (fun c s ↦ c = c₀ ∧ s = s₀)
        fun ds ds' c s ↦ ds = ds' ∧ s = s₀ ∧ ds.length = is.length ∧
          (∀ x, c (.inr x) = c₀ (.inr x)) ∧
          (∀ k, k ∉ (is.map leaf).map hKey → c (.inl k) = c₀ (.inl k)) ∧
          ∀ j (hj : j < is.length),
            c (.inl (hKey (leaf is[j]))) = some (digest320Equiv (ds.getD j default))
  | [], c₀, s₀, _, _ => by
    simp only [List.mapM_nil]
    exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.2, rfl, fun x ↦ by rw [h.1],
      fun d _ ↦ by rw [h.1], fun j hj ↦ absurd hj (by simp)⟩
  | i :: is, c₀, s₀, hc, hnd => by
    simp only [List.mapM_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    refine Coupled.bind' (Coupled.plantLeaf e (leaf i) c₀ s₀ (hc i List.mem_cons_self))
      fun d d' ↦ ?_
    refine Coupled.of_pre (P := d = d') (fun c s h ↦ h.1) fun hdd ↦ ?_
    subst hdd
    have hc₁ : ∀ i' ∈ is, (c₀.cacheQuery (.inl (hKey (leaf i))) (digest320Equiv d))
        (.inl (hKey (leaf i'))) = none := by
      intro i' hi'
      rw [QueryCache.cacheQuery_of_ne _ _ (by
        simpa using fun h : leaf i' = leaf i ↦ hnd.1 (h ▸ List.mem_map_of_mem hi'))]
      exact hc i' (List.mem_cons_of_mem _ hi')
    refine Coupled.bind' ((Coupled.plantLeaves e leaf is _ s₀ hc₁ hnd.2).mono
      (fun c s h ↦ ⟨h.2.1, h.2.2⟩) fun _ _ _ _ h ↦ h) fun ds ds' ↦ ?_
    refine Coupled.pure_pure fun c s h ↦ ?_
    obtain ⟨rfl, hs, hlen, hother, hout, hin⟩ := h
    refine ⟨rfl, hs, by simp [hlen], fun x ↦ ?_, fun x hx ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hother, QueryCache.cacheQuery_of_ne _ _ (by simp)]
    · rw [List.map_cons, List.map_cons, List.mem_cons, not_or] at hx
      rw [hout x hx.2, QueryCache.cacheQuery_of_ne _ _ (by simpa using hx.1)]
    · cases j with
      | zero =>
        rw [List.getElem_cons_zero,
          hout _ fun h ↦ hnd.1 ((List.mem_map_of_injective hKey_injective).mp h),
          QueryCache.cacheQuery_self]
        rfl
      | succ j =>
        rw [List.getElem_cons_succ, hin j (by simpa using hj)]
        rfl

/-- The caches stay related when the real cache gains answers at pending leaves. -/
theorem CacheRel.of_pending {e : List Bytes} {c₀ c : RomCache} {s : RomCache × List LazyEvent}
    (hg : CacheRel e c₀ s) (L : List Bytes) (hp : ∀ d ∈ L, Pending e s.2 d)
    (hother : ∀ x, c (.inr x) = c₀ (.inr x))
    (hout : ∀ k, k ∉ L.map hKey → c (.inl k) = c₀ (.inl k)) :
    CacheRel e c s where
  other x := (hother x).trans (hg.other x)
  same k hk := by
    refine (hout k fun h ↦ ?_).trans (hg.same k hk)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact hk d (hp d hd) rfl
  hidden := hg.hidden
  touched := hg.touched
  opened := hg.opened

/-- The levels above a level, from a level of `2^k` nodes up to the root. -/
def levelsTail {M : Type → Type} [Monad M] (H : Bytes → M Digest320) :
    ℕ → Array Digest320 → M (List (Array Digest320))
  | 0, _ => pure []
  | k + 1, level => do
    let up ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairH H (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    Prover.levelsH H k up

/-- The levels of a tree start with its leaves. -/
theorem levelsH_eq_cons {M : Type → Type} [Monad M] [LawfulMonad M]
    (H : Bytes → M Digest320) (k : ℕ) (level : Array Digest320) :
    Prover.levelsH H k level = (level :: ·) <$> levelsTail H k level := by
  cases k with
  | zero => simp [Prover.levelsH, levelsTail]
  | succ k => simp [Prover.levelsH, levelsTail, map_eq_bind_pure_comp]

/-- The levels of a tree above its leaves are a computation of `ZSpec`. -/
theorem isZ_levelsH (k : ℕ) (level : Array Digest320) :
    IsZ (Prover.levelsH lazyOps.hash k level) :=
  ⟨Prover.levelsH callH k level, by
    rw [lazyOps_hash]
    exact (Prover.levelsH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind callH k level).symm⟩

/-- The levels above a level are a computation of `ZSpec`. -/
theorem isZ_levelsTail (k : ℕ) (level : Array Digest320) :
    IsZ (levelsTail lazyOps.hash k level) := by
  cases k with
  | zero => exact IsZ.pure _
  | succ k =>
    refine IsZ.bind ?_ fun up ↦ isZ_levelsH k up
    rw [Array.mapM_eq_mapM_toList]
    exact (IsZ.mapM _ fun j ↦ isZ_hash _).map _

/-- **The real cache holds the leaf digests of a tree**: at the input of the hash for the bytes
of each row of the matrix, the digest of level `0` at that row. -/
def LeavesIn (c : RomCache) (height : ℕ) (word : Word) (levels : Array (Array Digest320)) : Prop :=
  ∀ x < 2 ^ height, c (.inl (hKey ((word x).flatMap K.toBytes))) =
    some (digest320Equiv ((levels.getD 0 #[]).getD x default))

/-- A cache with more answers holds the leaf digests still. -/
theorem LeavesIn.mono {c c' : RomCache} {height : ℕ} {word : Word}
    {levels : Array (Array Digest320)} (h : LeavesIn c height word levels) (hc : c ≤ c') :
    LeavesIn c' height word levels :=
  fun x hx ↦ hc (h x hx)

/-- **Planting a tree** beside building it: from related caches with the leaves of the matrix
distinct, pending and unanswered in the real cache, the real run builds the tree of the matrix by
hashing while the logged run plants a tree with the same levels; the caches stay related and the
real cache holds the leaf digests. -/
theorem Coupled.plantTree (e : List Bytes) (height : ℕ) (word : Word) :
    Coupled e (Prover.buildTreeH lazyOps.hash height word)
      (plantLevels lazyOps height)
      (fun c s ↦ CacheRel e c s ∧
        (∀ d ∈ leafContents height word, Pending e s.2 d ∧ c (.inl (hKey d)) = none) ∧
        (leafContents height word).Nodup)
      fun tree levels c s ↦ tree = ⟨height, word, levels⟩ ∧ CacheRel e c s ∧
        LeavesIn c height word levels := by
  refine Coupled.withInit fun c₀ s₀ ⟨hg, hp, hnd⟩ ↦ ?_
  simp only [Prover.buildTreeH, hashLeafH, plantLevels,
    Array.mapM_eq_mapM_toList, Array.toList_range, bind_map_left, levelsH_eq_cons]
  refine Coupled.bind' (mid := fun ds ds' c s ↦ ds = ds' ∧ (CacheRel e c s ∧
      LeavesIn c height word #[ds.toArray]))
    ((Coupled.plantLeaves e (fun x ↦ (word x).flatMap K.toBytes) (List.range (2 ^ height)) c₀ s₀
      (fun i hi ↦ (hp _ (List.mem_map_of_mem hi)).2) hnd).mono (fun _ _ h ↦ h) ?_) fun ds ds' ↦ ?_
  · rintro ds ds' c s ⟨rfl, rfl, hlen, hother, hout, hin⟩
    refine ⟨rfl, hg.of_pending (leafContents height word) (fun d hd ↦ (hp d hd).1) hother hout,
      fun x hx ↦ ?_⟩
    have := hin x (by simpa using hx)
    rw [List.getElem_range] at this
    simpa using this
  · refine Coupled.of_pre (P := ds = ds') (fun c s h ↦ h.1) fun hdd ↦ ?_
    subst hdd
    refine Coupled.bind' (mid := fun tl tl' c s ↦ tl = tl' ∧ CacheRel e c s ∧
        LeavesIn c height word #[ds.toArray])
      (((Coupled.ofZ (isZ_levelsTail height ds.toArray) e).frame
        (isZ_levelsTail height ds.toArray)
        (I := fun c _ ↦ LeavesIn c height word #[ds.toArray])
        (fun _ _ _ _ hc _ h ↦ h.mono hc)).mono (fun _ _ h ↦ h.2) fun _ _ _ _ h ↦
          ⟨h.1.1, h.1.2, h.2⟩) fun tl tl' ↦ ?_
    refine Coupled.pure_pure fun c s h ↦ ?_
    obtain ⟨rfl, hg', hl⟩ := h
    exact ⟨rfl, hg', fun x hx ↦ by simpa using hl x hx⟩

/-- Recording the leaves `L`, then anything, keeps a log that is bad with `L` planted bad. -/
theorem badKeeps_note_bind (L : List Bytes) (g : Unit → OracleComp LSpec δ) :
    BadKeeps L [] (lazyOps.note L >>= g) := by
  refine BadKeeps.bind (e₁ := []) (fun σ s hb w hw ↦ ?_) fun b ↦ badKeeps (List.Sublist.refl _) _
  rw [runL_note, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hb.note

end LeanPcs.Zk

end
