module

public import LeanSphincs.Proof.Seed.Coupling

@[expose] public section

/-!
# From two random oracles to one

The lazy two-oracle run of a computation is an average, over a uniform table of SHAKE256 answers on the
`short` inputs, of lazy one-oracle runs in which a SHAKE256 query is one Keccak-256 query on the same
input, whose answer is not read, then the answer of the table (`evalDist_counted_absorb`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.TwoOracles

variable [Params]

open Completeness SeedCoupling

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-! ### The two-oracle run and its count -/

/-- The uncounted interpreter of the two random oracles. -/
noncomputable def romImpl₂ : QueryImpl HashWorld (StateT (QueryCache HashesSpec) ProbComp) :=
  unifFwdImpl HashesSpec +
    (randomOracle : QueryImpl HashesSpec (StateT (QueryCache HashesSpec) ProbComp))

/-- The computation with the count of its hash calls, to either oracle, cached calls included. -/
noncomputable def countHashes₂ {α : Type} (comp : OracleComp HashWorld α) :
    OracleComp HashWorld (α × Nat) :=
  QueryCap.counted (fun input : HashWorld.Domain => input matches .inr _) comp

theorem simulateQ_countHashes₂ {α : Type} (comp : OracleComp HashWorld α) :
    simulateQ romImpl₂ (countHashes₂ comp) = (simulateQ Game.countedOracle comp).run := by
  rw [countHashes₂, QueryCap.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp only [romImpl₂, Game.countedOracle, QueryImpl.withAddCost_apply] <;> rfl

def joinCache (kc : QueryCache HashSpec) (sc : QueryCache ShakeSpec) : QueryCache HashesSpec :=
  QueryCache.ofFn fun
    | .inl input => kc input
    | .inr input => sc input

theorem joinCache_empty : joinCache ∅ ∅ = (∅ : QueryCache HashesSpec) := by
  refine QueryCache.ext fun input => ?_
  cases input <;> rfl

theorem joinCache_cacheQuery_inl (kc : QueryCache HashSpec) (sc : QueryCache ShakeSpec)
    (input : HashInput) (answer : HashOutput) :
    (joinCache kc sc).cacheQuery (.inl input) answer = joinCache (kc.cacheQuery input answer) sc := by
  refine QueryCache.ext fun query => ?_
  rcases query with query | query
  · by_cases hq : query = input
    · subst hq
      simp [joinCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hq (Sum.inl.inj h))]
      simp [joinCache, QueryCache.cacheQuery_of_ne _ _ hq]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl

theorem joinCache_cacheQuery_inr (kc : QueryCache HashSpec) (sc : QueryCache ShakeSpec)
    (input : HashInput) (answer : ShakeOutput) :
    (joinCache kc sc).cacheQuery (.inr input) answer = joinCache kc (sc.cacheQuery input answer) := by
  refine QueryCache.ext fun query => ?_
  rcases query with query | query
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl
  · by_cases hq : query = input
    · subst hq
      simp [joinCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hq (Sum.inr.inj h))]
      simp [joinCache, QueryCache.cacheQuery_of_ne _ _ hq]

theorem run'_query_bind₂ {α : Type} (input : HashWorld.Domain)
    (next : HashWorld.Range input → OracleComp HashWorld α) (cache : QueryCache HashesSpec) :
    (simulateQ romImpl₂ (liftM (HashWorld.query input) >>= next)).run' cache =
      ((romImpl₂ input).run cache >>= fun result =>
        (simulateQ romImpl₂ (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem left_draw {α : Type} (draw : unifSpec.Domain)
    (next : HashWorld.Range (.inl draw) → OracleComp HashWorld α) (cache : QueryCache HashesSpec) :
    (simulateQ romImpl₂ (liftM (HashWorld.query (.inl draw)) >>= next)).run' cache =
      ((liftM (unifSpec.query draw) : ProbComp _) >>= fun answer =>
        (simulateQ romImpl₂ (next answer)).run' cache) := by
  rw [run'_query_bind₂]
  change (((fun answer => (answer, cache)) <$> (liftM (unifSpec.query draw) : ProbComp _)) >>= _) = _
  exact bind_map_left (m := ProbComp) (fun answer => (answer, cache))
    (liftM (unifSpec.query draw) : ProbComp _)
    (fun result => (simulateQ romImpl₂ (next result.1)).run' result.2)

theorem left_hash {α : Type} (input : HashInput)
    (next : HashWorld.Range (.inr (.inl input)) → OracleComp HashWorld α)
    (kc : QueryCache HashSpec) (sc : QueryCache ShakeSpec) :
    (simulateQ romImpl₂ (liftM (HashWorld.query (.inr (.inl input))) >>= next)).run' (joinCache kc sc) =
      ((randomOracle (spec := HashSpec) input).run kc >>= fun result =>
        (simulateQ romImpl₂ (next result.1)).run' (joinCache result.2 sc)) := by
  rw [run'_query_bind₂]
  change ((randomOracle (spec := HashesSpec) (.inl input)).run (joinCache kc sc) >>= _) = _
  cases hc : kc input with
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ (show joinCache kc sc (.inl input) = some answer from hc),
        QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind]
  | none =>
      rw [QueryImpl.withCaching_run_none _ (show joinCache kc sc (.inl input) = none from hc),
        QueryImpl.withCaching_run_none _ hc]
      rw [bind_map_left]
      refine Eq.trans (bind_map_left (m := ProbComp)
        (fun u : HashOutput => ((u, (joinCache kc sc).cacheQuery (Sum.inl input) u) :
          HashOutput × QueryCache HashesSpec))
        (uniformSampleImpl (spec := HashSpec) input : ProbComp HashOutput)
        (fun result => (simulateQ romImpl₂ (next result.1)).run' result.2)) ?_
      simp only [joinCache_cacheQuery_inl]

theorem left_shake {α : Type} (input : HashInput)
    (next : HashWorld.Range (.inr (.inr input)) → OracleComp HashWorld α)
    (kc : QueryCache HashSpec) (sc : QueryCache ShakeSpec) :
    (simulateQ romImpl₂ (liftM (HashWorld.query (.inr (.inr input))) >>= next)).run' (joinCache kc sc) =
      ((randomOracle (spec := ShakeSpec) input).run sc >>= fun result =>
        (simulateQ romImpl₂ (next result.1)).run' (joinCache kc result.2)) := by
  rw [run'_query_bind₂]
  change ((randomOracle (spec := HashesSpec) (.inr input)).run (joinCache kc sc) >>= _) = _
  cases hc : sc input with
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ (show joinCache kc sc (.inr input) = some answer from hc),
        QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind]
  | none =>
      rw [QueryImpl.withCaching_run_none _ (show joinCache kc sc (.inr input) = none from hc),
        QueryImpl.withCaching_run_none _ hc]
      rw [bind_map_left]
      refine Eq.trans (bind_map_left (m := ProbComp)
        (fun u : ShakeOutput => ((u, (joinCache kc sc).cacheQuery (Sum.inr input) u) :
          ShakeOutput × QueryCache HashesSpec))
        (uniformSampleImpl (spec := ShakeSpec) input : ProbComp ShakeOutput)
        (fun result => (simulateQ romImpl₂ (next result.1)).run' result.2)) ?_
      simp only [joinCache_cacheQuery_inr]

/-! ### Absorbing the SHAKE256 queries -/

section Absorb

variable (short : HashInput → Prop) [DecidablePred short] [Finite {input : HashInput // short input}]

/-- The inputs whose SHAKE256 answers are a table. -/
abbrev ShortIn := {input : HashInput // short input}

noncomputable instance : Fintype (ShortIn short) := Fintype.ofFinite _

/-- A table of SHAKE256 answers on the short inputs. -/
abbrev STable := ShortIn short → ShakeOutput

noncomputable instance : SampleableType (STable short) := SampleableType.ofFintype (STable short)

/-- Cached answers take priority; the other short inputs read the sampled table. -/
def shortExt (sc : QueryCache ShakeSpec) (tbl : STable short) : STable short :=
  fun input => (sc input.1).getD (tbl input)

/-- The entries of a SHAKE256 cache at the inputs that are not short. -/
def longOnly (sc : QueryCache ShakeSpec) : QueryCache ShakeSpec :=
  QueryCache.ofFn fun input => if short input then none else sc input

omit [Finite {input : HashInput // short input}] in
theorem shortExt_empty (tbl : STable short) : shortExt short ∅ tbl = tbl := rfl

omit [Finite {input : HashInput // short input}] in
theorem longOnly_empty : longOnly short ∅ = (∅ : QueryCache ShakeSpec) := by
  refine QueryCache.ext fun input => ?_
  simp only [longOnly, QueryCache.ofFn_apply]
  split <;> rfl

noncomputable def forwardW (input : OracleWorld.Domain) :
    StateT (QueryCache ShakeSpec) (OracleComp OracleWorld) (OracleWorld.Range input) := fun st =>
  (fun answer => (answer, st)) <$> (liftM (OracleWorld.query input) : OracleComp OracleWorld _)

/-- The read of a SHAKE256 input that is not short in a private lazy table. -/
noncomputable def privateShake (input : HashInput) :
    StateT (QueryCache ShakeSpec) (OracleComp OracleWorld) ShakeOutput := fun st =>
  match st input with
  | some answer => pure (answer, st)
  | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
      (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput)

omit [Finite {input : HashInput // short input}] in
/-- The answer of an absorbed SHAKE256 query: the table for a short input, else the private lazy table. -/
noncomputable def shakeAnswer (gs : STable short) (input : HashInput) :
    StateT (QueryCache ShakeSpec) (OracleComp OracleWorld) ShakeOutput :=
  if h : short input then pure (gs ⟨input, h⟩) else privateShake input

omit [Finite {input : HashInput // short input}] in
/-- An absorbed SHAKE256 query: one Keccak-256 query on the same input, answer not read, then the answer. -/
noncomputable def absorbShake (gs : STable short) (input : HashInput) :
    StateT (QueryCache ShakeSpec) (OracleComp OracleWorld) ShakeOutput := fun st =>
  (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld HashOutput) >>= fun _ =>
    (shakeAnswer short gs input).run st

omit [Finite {input : HashInput // short input}] in
/-- The two-oracle world in the one-oracle world: SHAKE256 queries absorbed, the others forwarded. -/
noncomputable def absorbW (gs : STable short) :
    QueryImpl HashWorld (StateT (QueryCache ShakeSpec) (OracleComp OracleWorld))
  | .inl draw => forwardW (.inl draw)
  | .inr (.inl input) => forwardW (.inr input)
  | .inr (.inr input) => absorbShake short gs input

noncomputable def runAbsorbed {α : Type} (gs : STable short) (comp : OracleComp HashWorld α)
    (st : QueryCache ShakeSpec) (kc : QueryCache HashSpec) : ProbComp α :=
  (simulateQ romImpl ((simulateQ (absorbW short gs) comp).run' st)).run' kc

omit [Finite {input : HashInput // short input}] in
theorem absorb_query_bind {α : Type} (gs : STable short) (input : HashWorld.Domain)
    (next : HashWorld.Range input → OracleComp HashWorld α) (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW short gs) (liftM (HashWorld.query input) >>= next)).run' st =
      ((absorbW short gs input).run st >>= fun result =>
        (simulateQ (absorbW short gs) (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

omit [Finite {input : HashInput // short input}] in
theorem runAbsorbed_pure {α : Type} (gs : STable short) (value : α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) : runAbsorbed short gs (pure value) st kc = pure value := by
  simp only [runAbsorbed, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]

omit [Finite {input : HashInput // short input}] in
theorem runAbsorbed_forward {α : Type} (gs : STable short) (input : HashWorld.Domain)
    (target : OracleWorld.Domain) (cast : OracleWorld.Range target → HashWorld.Range input)
    (hforward : ∀ st, (absorbW short gs input).run st =
      (fun answer => (cast answer, st)) <$>
        (liftM (OracleWorld.query target) : OracleComp OracleWorld _))
    (next : HashWorld.Range input → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) :
    runAbsorbed short gs (liftM (HashWorld.query input) >>= next) st kc =
      ((romImpl target).run kc >>= fun result =>
        runAbsorbed short gs (next (cast result.1)) st result.2) := by
  rw [runAbsorbed, absorb_query_bind, hforward, bind_map_left, run'_query_bind]
  rfl

omit [Finite {input : HashInput // short input}] in
theorem runAbsorbed_draw {α : Type} (gs : STable short) (draw : unifSpec.Domain)
    (next : HashWorld.Range (.inl draw) → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) :
    runAbsorbed short gs (liftM (HashWorld.query (.inl draw)) >>= next) st kc =
      ((liftM (unifSpec.query draw) : ProbComp _) >>= fun answer =>
        runAbsorbed short gs (next answer) st kc) := by
  rw [runAbsorbed_forward short gs (.inl draw) (.inl draw) id (fun _ => rfl)]
  change (((fun answer => (answer, kc)) <$> (liftM (unifSpec.query draw) : ProbComp _)) >>= _) = _
  exact bind_map_left (m := ProbComp) (fun answer => (answer, kc))
    (liftM (unifSpec.query draw) : ProbComp _)
    (fun result => runAbsorbed short gs (next result.1) st result.2)

omit [Finite {input : HashInput // short input}] in
theorem runAbsorbed_hash {α : Type} (gs : STable short) (input : HashInput)
    (next : HashWorld.Range (.inr (.inl input)) → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) :
    runAbsorbed short gs (liftM (HashWorld.query (.inr (.inl input))) >>= next) st kc =
      ((randomOracle (spec := HashSpec) input).run kc >>= fun result =>
        runAbsorbed short gs (next result.1) st result.2) := by
  rw [runAbsorbed_forward short gs (.inr (.inl input)) (.inr input) id (fun _ => rfl)]
  rfl

omit [Finite {input : HashInput // short input}] in
/-- What follows the Keccak-256 query of an absorbed SHAKE256 query. -/
noncomputable def afterDummy {α : Type} (gs : STable short) (input : HashInput)
    (next : ShakeOutput → OracleComp HashWorld α) (st : QueryCache ShakeSpec) :
    OracleComp OracleWorld α :=
  (shakeAnswer short gs input).run st >>= fun result =>
    (simulateQ (absorbW short gs) (next result.1)).run' result.2

omit [Finite {input : HashInput // short input}] in
theorem evalDist_runAbsorbed_shake {α : Type} (gs : STable short) (input : HashInput)
    (next : HashWorld.Range (.inr (.inr input)) → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) :
    runAbsorbed short gs (liftM (HashWorld.query (.inr (.inr input))) >>= next) st kc =ᵈ
      (simulateQ romImpl (afterDummy short gs input next st)).run' kc := by
  refine EvalDistEq.trans ?_ (evalDist_presample_query (afterDummy short gs input next st) kc input).symm
  rw [runAbsorbed, absorb_query_bind]
  change ((simulateQ romImpl ((liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) >>=
    fun _ => afterDummy short gs input next st)).run' kc) =ᵈ _
  rw [run'_query_bind]
  exact EvalDistEq.rfl

omit [Finite {input : HashInput // short input}] in
theorem afterDummy_short {α : Type} (gs : STable short) (input : HashInput) (h : short input)
    (next : ShakeOutput → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) :
    (simulateQ romImpl (afterDummy short gs input next st)).run' kc =
      runAbsorbed short gs (next (gs ⟨input, h⟩)) st kc := by
  simp only [afterDummy, shakeAnswer, dite_eq_left h, StateT.run_pure, pure_bind, runAbsorbed]

omit [Finite {input : HashInput // short input}] in
theorem afterDummy_cached {α : Type} (gs : STable short) (input : HashInput) (h : ¬short input)
    (next : ShakeOutput → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) (answer : ShakeOutput) (hst : st input = some answer) :
    (simulateQ romImpl (afterDummy short gs input next st)).run' kc =
      runAbsorbed short gs (next answer) st kc := by
  have hrun : (privateShake input).run st =
      (pure (answer, st) : OracleComp OracleWorld (ShakeOutput × QueryCache ShakeSpec)) := by
    show (match st input with
      | some answer => pure (answer, st)
      | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
          (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput)) = _
    rw [hst]
  simp only [afterDummy, shakeAnswer, dite_eq_right h, hrun, pure_bind, runAbsorbed]

omit [Finite {input : HashInput // short input}] in
theorem afterDummy_fresh {α : Type} (gs : STable short) (input : HashInput) (h : ¬short input)
    (next : ShakeOutput → OracleComp HashWorld α) (st : QueryCache ShakeSpec)
    (kc : QueryCache HashSpec) (hst : st input = none) :
    (simulateQ romImpl (afterDummy short gs input next st)).run' kc =
      (($ᵗ ShakeOutput : ProbComp ShakeOutput) >>= fun answer =>
        runAbsorbed short gs (next answer) (st.cacheQuery input answer) kc) := by
  have hrun : (privateShake input).run st =
      (fun answer => (answer, st.cacheQuery input answer)) <$>
        (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput) := by
    show (match st input with
      | some answer => pure (answer, st)
      | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
          (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput)) = _
    rw [hst]
  simp only [afterDummy, shakeAnswer, dite_eq_right h, hrun, bind_map_left, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, run_lift_prob, map_bind, runAbsorbed]

/-! ### The front lemma -/

omit [Finite {input : HashInput // short input}] in
theorem shortExt_cacheQuery_short (sc : QueryCache ShakeSpec) (tbl : STable short)
    {input : HashInput} (h : short input) (hnone : sc input = none) (answer : ShakeOutput) :
    shortExt short (sc.cacheQuery input answer) tbl =
      shortExt short sc (Function.update tbl ⟨input, h⟩ answer) := by
  funext query
  by_cases hq : query = ⟨input, h⟩
  · subst hq
    simp [shortExt, hnone]
  · have hne : query.1 ≠ input := fun heq => hq (Subtype.ext heq)
    simp only [shortExt, QueryCache.cacheQuery_of_ne _ _ hne, Function.update_of_ne hq]

omit [Finite {input : HashInput // short input}] in
theorem shortExt_cacheQuery_long (sc : QueryCache ShakeSpec) (tbl : STable short)
    {input : HashInput} (h : ¬short input) (answer : ShakeOutput) :
    shortExt short (sc.cacheQuery input answer) tbl = shortExt short sc tbl := by
  funext query
  have hne : query.1 ≠ input := fun heq => h (heq ▸ query.2)
  simp only [shortExt, QueryCache.cacheQuery_of_ne _ _ hne]

omit [Finite {input : HashInput // short input}] in
theorem longOnly_cacheQuery_short (sc : QueryCache ShakeSpec) {input : HashInput} (h : short input)
    (answer : ShakeOutput) : longOnly short (sc.cacheQuery input answer) = longOnly short sc := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst hq
    simp [longOnly, h]
  · simp only [longOnly, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

omit [Finite {input : HashInput // short input}] in
theorem longOnly_cacheQuery_long (sc : QueryCache ShakeSpec) {input : HashInput} (h : ¬short input)
    (answer : ShakeOutput) :
    longOnly short (sc.cacheQuery input answer) = (longOnly short sc).cacheQuery input answer := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst hq
    simp [longOnly, h]
  · simp only [longOnly, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

/-- The lazy two-oracle run of a computation, from any caches, has the law of its one-oracle run with
the SHAKE256 queries absorbed, averaged over a uniform table of SHAKE256 answers on the short inputs. -/
theorem evalDist_absorb {α : Type} (comp : OracleComp HashWorld α) (kc : QueryCache HashSpec)
    (sc : QueryCache ShakeSpec) :
    (simulateQ romImpl₂ comp).run' (joinCache kc sc) =ᵈ
      (do
        let tbl ← $ᵗ (STable short)
        (simulateQ romImpl ((simulateQ (absorbW short (shortExt short sc tbl)) comp).run'
          (longOnly short sc))).run' kc) := by
  show _ =ᵈ (do
    let tbl ← $ᵗ (STable short)
    runAbsorbed short (shortExt short sc tbl) comp (longOnly short sc) kc)
  induction comp using OracleComp.inductionOn generalizing kc sc with
  | pure value =>
      simp only [runAbsorbed_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      rcases input with draw | input | input
      · dsimp only [HashWorld] at next ih ⊢
        rw [left_draw]
        simp only [runAbsorbed_draw]
        refine EvalDistEq.trans (my := (liftM (unifSpec.query draw) : ProbComp _) >>= fun answer =>
          ($ᵗ (STable short)) >>= fun tbl =>
            runAbsorbed short (shortExt short sc tbl) (next answer) (longOnly short sc) kc) ?_ ?_
        · exact EvalDistEq.bind_right _ (fun answer => ih answer kc sc)
        · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      · dsimp only [HashWorld] at next ih ⊢
        rw [left_hash]
        simp only [runAbsorbed_hash]
        cases hc : kc input with
        | some answer =>
            simp only [QueryImpl.withCaching_run_some _ hc, pure_bind]
            exact ih answer kc sc
        | none =>
            simp only [QueryImpl.withCaching_run_none _ hc, bind_map_left]
            refine EvalDistEq.trans (my := (uniformSampleImpl (spec := HashSpec) input :
                ProbComp HashOutput) >>= fun answer =>
              ($ᵗ (STable short)) >>= fun tbl =>
                runAbsorbed short (shortExt short sc tbl) (next answer) (longOnly short sc)
                  (kc.cacheQuery input answer)) ?_ ?_
            · exact EvalDistEq.bind_right _ (fun answer => ih answer (kc.cacheQuery input answer) sc)
            · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      · dsimp only [HashWorld] at next ih ⊢
        rw [left_shake]
        have hright : ∀ tbl : STable short,
            runAbsorbed short (shortExt short sc tbl)
              (liftM (HashWorld.query (.inr (.inr input))) >>= next) (longOnly short sc) kc =ᵈ
            (simulateQ romImpl (afterDummy short (shortExt short sc tbl) input next
              (longOnly short sc))).run' kc :=
          fun tbl => evalDist_runAbsorbed_shake short _ input next _ kc
        refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ hright).symm
        cases hc : sc input with
        | some answer =>
            rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
            refine (ih answer kc sc).trans (EvalDistEq.bind_right _ (fun tbl => ?_))
            by_cases hshort : short input
            · rw [afterDummy_short short _ input hshort]
              simp only [shortExt, hc, Option.getD_some, EvalDistEq.refl]
            · rw [afterDummy_cached short _ input hshort next _ kc answer
                (by simp only [longOnly, QueryCache.ofFn_apply, ite_eq_right hshort, hc])]
        | none =>
            rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
            by_cases hshort : short input
            · let ψ : STable short → ProbComp α := fun tbl =>
                runAbsorbed short (shortExt short sc tbl)
                  (next (shortExt short sc tbl ⟨input, hshort⟩)) (longOnly short sc) kc
              have hafter : ∀ tbl : STable short,
                  (simulateQ romImpl (afterDummy short (shortExt short sc tbl) input next
                    (longOnly short sc))).run' kc = ψ tbl :=
                fun tbl => afterDummy_short short _ input hshort next _ kc
              simp only [hafter]
              have hupdate : ∀ (answer : ShakeOutput) (tbl : STable short),
                  runAbsorbed short (shortExt short (sc.cacheQuery input answer) tbl) (next answer)
                    (longOnly short (sc.cacheQuery input answer)) kc =
                    ψ (Function.update tbl ⟨input, hshort⟩ answer) := by
                intro answer tbl
                simp only [ψ, shortExt_cacheQuery_short short sc tbl hshort hc answer,
                  longOnly_cacheQuery_short short sc hshort answer]
                congr 2
                simp [shortExt, hc]
              refine EvalDistEq.trans (my := (uniformSampleImpl (spec := ShakeSpec) input :
                  ProbComp ShakeOutput) >>=
                fun answer => ($ᵗ (STable short)) >>= fun tbl =>
                  ψ (Function.update tbl ⟨input, hshort⟩ answer)) ?_ ?_
              · refine EvalDistEq.bind_right _ (fun answer => ?_)
                refine (ih answer kc (sc.cacheQuery input answer)).trans ?_
                simp only [hupdate, EvalDistEq.refl]
              · change (($ᵗ ShakeOutput : ProbComp ShakeOutput) >>= fun answer =>
                  ($ᵗ (STable short)) >>= fun tbl =>
                    ψ (Function.update tbl ⟨input, hshort⟩ answer)) =ᵈ (($ᵗ (STable short)) >>= ψ)
                calc (($ᵗ ShakeOutput : ProbComp ShakeOutput) >>= fun answer =>
                      ($ᵗ (STable short)) >>= fun tbl =>
                        ψ (Function.update tbl ⟨input, hshort⟩ answer))
                    = ((($ᵗ ShakeOutput : ProbComp ShakeOutput) >>= fun answer =>
                          ($ᵗ (STable short)) >>= fun tbl =>
                            pure (Function.update tbl ⟨input, hshort⟩ answer)) >>= ψ) := by
                      simp only [bind_assoc, pure_bind]
                  _ =ᵈ (($ᵗ (STable short)) >>= ψ) :=
                      (uniformSample_bind_update_evalDistEq (D := ShortIn short)
                        (R := ShakeOutput) ⟨input, hshort⟩).bind_left ψ
            · have hafter : ∀ tbl : STable short,
                  (simulateQ romImpl (afterDummy short (shortExt short sc tbl) input next
                    (longOnly short sc))).run' kc =
                  (($ᵗ ShakeOutput : ProbComp ShakeOutput) >>= fun answer =>
                    runAbsorbed short (shortExt short sc tbl) (next answer)
                      ((longOnly short sc).cacheQuery input answer) kc) :=
                fun tbl => afterDummy_fresh short _ input hshort next _ kc
                  (by simp only [longOnly, QueryCache.ofFn_apply, ite_eq_right hshort, hc])
              simp only [hafter]
              refine EvalDistEq.trans (my := (uniformSampleImpl (spec := ShakeSpec) input :
                  ProbComp ShakeOutput) >>=
                fun answer => ($ᵗ (STable short)) >>= fun tbl =>
                  runAbsorbed short (shortExt short sc tbl) (next answer)
                    ((longOnly short sc).cacheQuery input answer) kc) ?_ ?_
              · refine EvalDistEq.bind_right _ (fun answer => ?_)
                refine (ih answer kc (sc.cacheQuery input answer)).trans ?_
                simp only [shortExt_cacheQuery_long short sc _ hshort answer,
                  longOnly_cacheQuery_long short sc hshort answer, EvalDistEq.refl]
              · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ### Counting the hash calls -/

omit [Finite {input : HashInput // short input}] in
theorem countHashQueries_shakeAnswer (gs : STable short) (input : HashInput)
    (st : QueryCache ShakeSpec) :
    countHashQueries ((shakeAnswer short gs input).run st) =
      (fun result => (result, 0)) <$> (shakeAnswer short gs input).run st := by
  by_cases hshort : short input
  · simp only [shakeAnswer, dite_eq_left hshort, StateT.run_pure, map_pure]
    rfl
  · simp only [shakeAnswer, dite_eq_right hshort]
    show countHashQueries (match st input with
      | some answer => pure (answer, st)
      | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
          (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput)) =
      (fun result => (result, 0)) <$> (match st input with
      | some answer => pure (answer, st)
      | none => (fun answer => (answer, st.cacheQuery input answer)) <$>
          (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) : OracleComp OracleWorld ShakeOutput))
    cases st input with
    | some answer =>
        simp only [map_pure]
        rfl
    | none =>
        simp only [countHashQueries, QueryCap.counted_map, Functor.map_map]
        change _ <$> countHashQueries (liftM ($ᵗ ShakeOutput : ProbComp ShakeOutput) :
          OracleComp OracleWorld ShakeOutput) = _
        rw [countHashQueries_lift_prob, Functor.map_map]

omit [Finite {input : HashInput // short input}] in
theorem countHashQueries_absorbW (gs : STable short) (input : HashWorld.Domain)
    (st : QueryCache ShakeSpec) :
    countHashQueries ((absorbW short gs input).run st) =
      (fun result => (result,
        if (fun query : HashWorld.Domain => query matches .inr _) input then 1 else 0)) <$>
        (absorbW short gs input).run st := by
  rcases input with draw | input | input
  · show countHashQueries ((fun answer => (answer, st)) <$>
      (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _)) = _ <$> (_ <$> _)
    rw [countHashQueries, QueryCap.counted_map, QueryCap.counted_query, Functor.map_map,
      Functor.map_map]
  · show countHashQueries ((fun answer => (answer, st)) <$>
      (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _)) = _ <$> (_ <$> _)
    rw [countHashQueries, QueryCap.counted_map, QueryCap.counted_query, Functor.map_map,
      Functor.map_map]
  · show countHashQueries ((liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld HashOutput) >>=
      fun _ => (shakeAnswer short gs input).run st) = _ <$> (_ >>= _)
    rw [countHashQueries_query_bind]
    simp only [countHashQueries_shakeAnswer, map_bind, bind_pure_comp, Functor.map_map, Nat.add_zero]
    rfl

omit [Finite {input : HashInput // short input}] in
/-- The hash calls of a two-oracle computation are the Keccak-256 calls of the computation absorbed. -/
theorem absorbW_countHashes₂ {α : Type} (gs : STable short) (comp : OracleComp HashWorld α)
    (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW short gs) (countHashes₂ comp)).run' st =
      countHashQueries ((simulateQ (absorbW short gs) comp).run' st) := by
  induction comp using OracleComp.inductionOn generalizing st with
  | pure value =>
      simp only [countHashes₂, QueryCap.counted_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
        map_pure]
      rfl
  | query_bind input next ih =>
      have hstep : ∀ (state : QueryCache ShakeSpec) (answer : HashWorld.Range input),
          (simulateQ (absorbW short gs) (countHashes₂ (next answer) >>= fun result =>
            (pure (result.1, (if (fun query : HashWorld.Domain => query matches .inr _) input
              then 1 else 0) + result.2) : OracleComp HashWorld (α × Nat)))).run' state =
          (fun result : α × Nat => (result.1,
            (if (fun query : HashWorld.Domain => query matches .inr _) input then 1 else 0) +
              result.2)) <$> countHashQueries ((simulateQ (absorbW short gs) (next answer)).run' state) := by
        intro state answer
        rw [← ih answer state]
        simp only [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
      rw [countHashes₂, QueryCap.counted_query_bind, absorb_query_bind, absorb_query_bind,
        countHashQueries, QueryCap.counted_bind]
      change _ = (countHashQueries ((absorbW short gs input).run st) >>= _)
      rw [countHashQueries_absorbW, bind_map_left]
      refine bind_congr (fun result => ?_)
      refine (hstep result.2 result.1).trans ?_
      simp only [bind_pure_comp]
      rfl

/-- From empty caches, the output and the number of hash calls of the lazy two-oracle run have the law
of the output and the number of Keccak-256 calls of the absorbed run, averaged over a uniform table. -/
theorem evalDist_counted_absorb {α : Type} (comp : OracleComp HashWorld α) :
    (simulateQ Game.countedOracle comp).run.run' ∅ =ᵈ
      (do
        let tbl ← $ᵗ (STable short)
        (simulateQ Security.countedOracle ((simulateQ (absorbW short tbl) comp).run' ∅)).run.run' ∅) := by
  rw [← simulateQ_countHashes₂, ← joinCache_empty]
  refine (evalDist_absorb short _ _ _).trans (EvalDistEq.bind_right _ (fun tbl => ?_))
  rw [shortExt_empty, longOnly_empty, absorbW_countHashes₂, simulateQ_countHashQueries]

end Absorb

end leanSphincs.Security.TwoOracles
