module

public import FORS.ScanSigner.Scan
public import Common.TwoHash.Signature

@[expose] public section

/-!
# From two random oracles to one

The lazy run of a computation with two random oracles, Keccak-256 (`HashSpec`) and an XOF with
answers in `W`, is an average, over a uniform table `gs` of XOF answers on the inputs `xshort`
selects, of lazy one-oracle runs (`evalDist_absorb`) in which: a short Keccak-256 query is the one
oracle's; a long one is answered by a private lazy table; an XOF query on `x` is one Keccak-256 query
on `dummy x`, whose answer is not read, then `gs` at `x` if `x` is selected, else a private lazy
table (`absorbW`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open Short Internalize

attribute [local instance] Classical.propDecidable

/-- The XOF oracle. -/
abbrev XSpec (W : Type) := HashInput →ₒ W

/-- The two random oracles. -/
abbrev Ro2 (W : Type) := Common.TwoHash.RoSpec HashOutput W

/-- The world of the two random oracles. -/
abbrev World2 (W : Type) := Common.TwoHash.World HashOutput W

/-- The private lazy tables of the long inputs, Keccak-256's and the XOF's. -/
abbrev PState (W : Type) := QueryCache HashSpec × QueryCache (XSpec W)

section Absorb

variable {W : Type} [SampleableType W] [Fintype W] [Nonempty W]
  (xshort : HashInput → Prop) [Finite {x : HashInput // xshort x}] (dummy : HashInput → HashInput)

/-- The selected XOF inputs. -/
abbrev XIn := {x : HashInput // xshort x}

noncomputable instance : Fintype (XIn xshort) := Fintype.ofFinite _

/-- A table of XOF answers on the selected inputs. -/
abbrev XTable (W : Type) := XIn xshort → W

noncomputable instance : SampleableType (XTable xshort W) := SampleableType.ofFintype _

/-- One cache of the two oracles from a cache of each. -/
noncomputable def joinCache (hc : QueryCache HashSpec) (xc : QueryCache (XSpec W)) : QueryCache (Ro2 W) :=
  QueryCache.ofFn fun
    | .inl input => hc input
    | .inr input => xc input

/-- Cached answers first; the other selected inputs read the table. -/
def shortExt (xc : QueryCache (XSpec W)) (tbl : XTable xshort W) : XTable xshort W :=
  fun input => (xc input.1).getD (tbl input)

/-- The entries of an XOF cache at the inputs that are not selected. -/
noncomputable def longOnly (xc : QueryCache (XSpec W)) : QueryCache (XSpec W) :=
  QueryCache.ofFn fun input => if xshort input then none else xc input

omit [SampleableType W] [Fintype W] [Nonempty W] in
theorem joinCache_cacheQuery_inl (hc : QueryCache HashSpec) (xc : QueryCache (XSpec W))
    (input : HashInput) (answer : HashOutput) :
    (joinCache hc xc).cacheQuery (.inl input) answer = joinCache (hc.cacheQuery input answer) xc := by
  refine QueryCache.ext fun query => ?_
  rcases query with query | query
  · by_cases hq : query = input
    · subst hq
      simp [joinCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hq (Sum.inl.inj h))]
      simp [joinCache, QueryCache.cacheQuery_of_ne _ _ hq]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl

omit [SampleableType W] [Fintype W] [Nonempty W] in
theorem joinCache_cacheQuery_inr (hc : QueryCache HashSpec) (xc : QueryCache (XSpec W))
    (input : HashInput) (answer : W) :
    (joinCache hc xc).cacheQuery (.inr input) answer = joinCache hc (xc.cacheQuery input answer) := by
  refine QueryCache.ext fun query => ?_
  rcases query with query | query
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl
  · by_cases hq : query = input
    · subst hq
      simp [joinCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hq (Sum.inr.inj h))]
      simp [joinCache, QueryCache.cacheQuery_of_ne _ _ hq]

omit [SampleableType W] [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem shortExt_cacheQuery_short (xc : QueryCache (XSpec W)) (tbl : XTable xshort W)
    {input : HashInput} (h : xshort input) (hnone : xc input = none) (answer : W) :
    shortExt xshort (xc.cacheQuery input answer) tbl =
      shortExt xshort xc (Function.update tbl ⟨input, h⟩ answer) := by
  funext query
  by_cases hq : query = ⟨input, h⟩
  · subst hq
    simp [shortExt, hnone]
  · have hne : query.1 ≠ input := fun heq => hq (Subtype.ext heq)
    simp only [shortExt, QueryCache.cacheQuery_of_ne _ _ hne, Function.update_of_ne hq]

omit [SampleableType W] [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem shortExt_cacheQuery_long (xc : QueryCache (XSpec W)) (tbl : XTable xshort W)
    {input : HashInput} (h : ¬xshort input) (answer : W) :
    shortExt xshort (xc.cacheQuery input answer) tbl = shortExt xshort xc tbl := by
  funext query
  have hne : query.1 ≠ input := fun heq => h (heq ▸ query.2)
  simp only [shortExt, QueryCache.cacheQuery_of_ne _ _ hne]

omit [SampleableType W] [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem longOnly_cacheQuery_short (xc : QueryCache (XSpec W)) {input : HashInput} (h : xshort input)
    (answer : W) : longOnly xshort (xc.cacheQuery input answer) = longOnly xshort xc := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst hq
    simp [longOnly, h]
  · simp only [longOnly, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

omit [SampleableType W] [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem longOnly_cacheQuery_long (xc : QueryCache (XSpec W)) {input : HashInput} (h : ¬xshort input)
    (answer : W) :
    longOnly xshort (xc.cacheQuery input answer) = (longOnly xshort xc).cacheQuery input answer := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst hq
    simp [longOnly, h]
  · simp only [longOnly, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

/-- A query of the one-oracle world, the private tables kept. -/
noncomputable def forwardW (input : OracleWorld.Domain) :
    StateT (PState W) (OracleComp OracleWorld) (OracleWorld.Range input) := fun st =>
  (fun answer => (answer, st)) <$> (liftM (OracleWorld.query input) : OracleComp OracleWorld _)

/-- A long Keccak-256 input read in the private lazy table. -/
noncomputable def privateH (input : HashInput) : StateT (PState W) (OracleComp OracleWorld) HashOutput :=
  fun st => match st.1 input with
  | some answer => pure (answer, st)
  | none => (fun answer => (answer, (st.1.cacheQuery input answer, st.2))) <$>
      (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput)

/-- An XOF input that is not selected, read in the private lazy table. -/
noncomputable def privateX (input : HashInput) : StateT (PState W) (OracleComp OracleWorld) W :=
  fun st => match st.2 input with
  | some answer => pure (answer, st)
  | none => (fun answer => (answer, (st.1, st.2.cacheQuery input answer))) <$>
      (liftM ($ᵗ W : ProbComp W) : OracleComp OracleWorld W)

/-- The answer of an absorbed XOF query: the table on a selected input, else the private table. -/
noncomputable def xAnswer (gs : XTable xshort W) (input : HashInput) :
    StateT (PState W) (OracleComp OracleWorld) W :=
  if h : xshort input then pure (gs ⟨input, h⟩) else privateX input

/-- The two-oracle world in the one-oracle world. -/
noncomputable def absorbW (gs : XTable xshort W) :
    QueryImpl (World2 W) (StateT (PState W) (OracleComp OracleWorld))
  | .inl draw => forwardW (.inl draw)
  | .inr (.inl input) => if IsShort input then forwardW (.inr input) else privateH input
  | .inr (.inr input) => fun st =>
      (liftM (OracleWorld.query (.inr (dummy input))) : OracleComp OracleWorld HashOutput) >>= fun _ =>
        (xAnswer xshort gs input).run st

/-- The absorbed run: the private tables `st`, the one oracle's cache `hs`. -/
noncomputable def runAbsorbed {α : Type} (gs : XTable xshort W) (comp : OracleComp (World2 W) α)
    (st : PState W) (hs : QueryCache HashSpec) : ProbComp α :=
  (simulateQ HashSpec.romImpl ((simulateQ (absorbW xshort dummy gs) comp).run' st)).run' hs

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem runAbsorbed_pure {α : Type} (gs : XTable xshort W) (value : α) (st : PState W)
    (hs : QueryCache HashSpec) : runAbsorbed xshort dummy gs (pure value) st hs = pure value := by
  simp only [runAbsorbed, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
theorem runAbsorbed_query_bind {α : Type} (gs : XTable xshort W) (input : (World2 W).Domain)
    (next : (World2 W).Range input → OracleComp (World2 W) α) (st : PState W) (hs : QueryCache HashSpec) :
    runAbsorbed xshort dummy gs (liftM ((World2 W).query input) >>= next) st hs =
      (simulateQ HashSpec.romImpl ((absorbW xshort dummy gs input).run st >>= fun result =>
        (simulateQ (absorbW xshort dummy gs) (next result.1)).run' result.2)).run' hs := by
  simp only [runAbsorbed, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem romImpl_run'_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) (hs : QueryCache HashSpec) :
    (simulateQ HashSpec.romImpl ((liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= next)).run' hs =
      ((HashSpec.romImpl input).run hs >>= fun result =>
        (simulateQ HashSpec.romImpl (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem romImpl_run'_map_bind {α β γ : Type} (x : OracleComp OracleWorld α) (g : α → β)
    (next : β → OracleComp OracleWorld γ) (hs : QueryCache HashSpec) :
    (simulateQ HashSpec.romImpl ((g <$> x) >>= next)).run' hs =
      (simulateQ HashSpec.romImpl (x >>= fun a => next (g a))).run' hs := by
  rw [bind_map_left]

theorem romImpl_run'_liftProb_bind {α β : Type} (p : ProbComp α) (next : α → OracleComp OracleWorld β)
    (hs : QueryCache HashSpec) :
    (simulateQ HashSpec.romImpl ((liftM p : OracleComp OracleWorld α) >>= next)).run' hs =
      (p >>= fun a => (simulateQ HashSpec.romImpl (next a)).run' hs) := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [show (simulateQ HashSpec.romImpl (liftM p : OracleComp OracleWorld α)).run hs =
    (fun a => (a, hs)) <$> p from roSim.run_liftM _ p hs, bind_map_left]

theorem evalDistEq_map_bind_left {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → ProbComp γ)
    (rhs : ProbComp γ) (h : (x >>= fun a => g (f a)) =ᵈ rhs) : ((f <$> x) >>= g) =ᵈ rhs := by
  rw [bind_map_left]
  exact h

theorem left_query_bind {α : Type} (input : (World2 W).Domain)
    (next : (World2 W).Range input → OracleComp (World2 W) α) (c : QueryCache (Ro2 W)) :
    (simulateQ (Ro2 W).romImpl (liftM ((World2 W).query input) >>= next)).run' c =
      ((Ro2 W).romImpl input).run c >>= fun result =>
        (simulateQ (Ro2 W).romImpl (next result.1)).run' result.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

omit [Fintype W] [Nonempty W] [Finite {x : HashInput // xshort x}] in
/-- An absorbed XOF query has the law of its answer without the Keccak-256 query before it. -/
theorem evalDist_runAbsorbed_x {α : Type} (gs : XTable xshort W) (input : HashInput)
    (next : W → OracleComp (World2 W) α) (st : PState W) (hs : QueryCache HashSpec) :
    runAbsorbed xshort dummy gs (liftM ((World2 W).query (.inr (.inr input))) >>= next) st hs =ᵈ
      (simulateQ HashSpec.romImpl ((xAnswer xshort gs input).run st >>= fun result =>
        (simulateQ (absorbW xshort dummy gs) (next result.1)).run' result.2)).run' hs := by
  rw [runAbsorbed_query_bind]
  change (simulateQ HashSpec.romImpl (((liftM (OracleWorld.query (.inr (dummy input))) :
    OracleComp OracleWorld HashOutput) >>= fun _ => (xAnswer xshort gs input).run st) >>= _)).run' hs =ᵈ _
  rw [bind_assoc]
  refine EvalDistEq.trans ?_ (Common.evalDist_romImpl_prepend _
    (liftM (OracleWorld.query (.inr (dummy input))) : OracleComp OracleWorld HashOutput) hs).symm
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  exact EvalDistEq.rfl

/-- **Two oracles to one.** The lazy two-oracle run of a computation, from any caches, has the law
of its absorbed run averaged over a uniform table of XOF answers on the selected inputs. -/
theorem evalDist_absorb {α : Type} (comp : OracleComp (World2 W) α) (hs hl : QueryCache HashSpec)
    (xc : QueryCache (XSpec W)) :
    (simulateQ (Ro2 W).romImpl comp).run' (joinCache (merge hs hl) xc) =ᵈ
      (($ᵗ XTable xshort W) >>= fun tbl =>
        runAbsorbed xshort dummy (shortExt xshort xc tbl) comp (hl, longOnly xshort xc) hs) := by
  induction comp using OracleComp.inductionOn generalizing hs hl xc with
  | pure value =>
      simp only [runAbsorbed_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      rw [left_query_bind]
      rcases input with draw | input | input
      · -- a private draw
        change ((fun answer => (answer, _)) <$> (liftM (unifSpec.query draw) : ProbComp _) >>= _) =ᵈ _
        refine evalDistEq_map_bind_left _ _ _ _ ?_
        have hright : ∀ tbl : XTable xshort W,
            runAbsorbed xshort dummy (shortExt xshort xc tbl)
              (liftM ((World2 W).query (.inl draw)) >>= next) (hl, longOnly xshort xc) hs =
            ((liftM (unifSpec.query draw) : ProbComp _) >>= fun answer =>
              runAbsorbed xshort dummy (shortExt xshort xc tbl) (next answer) (hl, longOnly xshort xc) hs) := by
          intro tbl
          rw [runAbsorbed_query_bind]
          change (simulateQ HashSpec.romImpl ((((fun answer => (answer, _)) <$>
            (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _))) >>= _)).run' hs = _
          rw [romImpl_run'_map_bind, romImpl_run'_query_bind]
          change ((fun answer => (answer, hs)) <$> (liftM (unifSpec.query draw) : ProbComp _)) >>= _ = _
          exact bind_map_left _ _ _
        simp only [hright]
        refine EvalDistEq.trans (EvalDistEq.bind_right _ fun answer => ih answer hs hl xc) ?_
        exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      · -- a Keccak-256 query
        by_cases hshort : IsShort input
        · have hright : ∀ tbl : XTable xshort W,
              runAbsorbed xshort dummy (shortExt xshort xc tbl)
                (liftM ((World2 W).query (.inr (.inl input))) >>= next) (hl, longOnly xshort xc) hs =
              ((randomOracle (spec := HashSpec) input).run hs >>= fun result =>
                runAbsorbed xshort dummy (shortExt xshort xc tbl) (next result.1)
                  (hl, longOnly xshort xc) result.2) := by
            intro tbl
            rw [runAbsorbed_query_bind]
            change (simulateQ HashSpec.romImpl ((if IsShort input then forwardW (.inr input) else
              privateH input).run (hl, longOnly xshort xc) >>= _)).run' hs = _
            rw [ite_eq_left hshort]
            change (simulateQ HashSpec.romImpl (((fun answer => (answer, _)) <$>
              (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _)) >>= _)).run' hs = _
            rw [romImpl_run'_map_bind, romImpl_run'_query_bind]
            rfl
          simp only [hright]
          change ((randomOracle (spec := Ro2 W) (.inl input)).run (joinCache (merge hs hl) xc) >>= _) =ᵈ _
          have hc : joinCache (merge hs hl) xc (.inl input) = hs input := by
            simp [joinCache, merge, hshort]
          cases hcache : hs input with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ (hc.trans hcache), pure_bind]
              simp only [QueryImpl.withCaching_run_some _ hcache, pure_bind]
              exact ih answer hs hl xc
          | none =>
              rw [QueryImpl.withCaching_run_none _ (hc.trans hcache)]
              refine evalDistEq_map_bind_left _ _ _ _ ?_
              simp only [QueryImpl.withCaching_run_none _ hcache, bind_map_left,
                joinCache_cacheQuery_inl, merge_cacheQuery_short hs hl hshort]
              refine EvalDistEq.trans (EvalDistEq.bind_right _ fun answer =>
                ih answer (hs.cacheQuery input answer) hl xc) ?_
              exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
        · have hright : ∀ tbl : XTable xshort W,
              runAbsorbed xshort dummy (shortExt xshort xc tbl)
                (liftM ((World2 W).query (.inr (.inl input))) >>= next) (hl, longOnly xshort xc) hs =
              (simulateQ HashSpec.romImpl ((privateH input).run (hl, longOnly xshort xc) >>= fun result =>
                (simulateQ (absorbW xshort dummy (shortExt xshort xc tbl)) (next result.1)).run'
                  result.2)).run' hs := by
            intro tbl
            rw [runAbsorbed_query_bind]
            change (simulateQ HashSpec.romImpl ((if IsShort input then forwardW (.inr input) else
              privateH input).run (hl, longOnly xshort xc) >>= _)).run' hs = _
            rw [ite_eq_right hshort]
            rfl
          simp only [hright]
          change ((randomOracle (spec := Ro2 W) (.inl input)).run (joinCache (merge hs hl) xc) >>= _) =ᵈ _
          have hc : joinCache (merge hs hl) xc (.inl input) = hl input := by
            simp [joinCache, merge, hshort]
          cases hcache : hl input with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ (hc.trans hcache), pure_bind]
              have hrun : (privateH (W := W) input).run (hl, longOnly xshort xc) =
                  pure (answer, (hl, longOnly xshort xc)) := by
                change (match hl input with
                  | some answer => pure (answer, (hl, longOnly xshort xc))
                  | none => _) = _
                rw [hcache]
              simp only [hrun, pure_bind]
              exact ih answer hs hl xc
          | none =>
              rw [QueryImpl.withCaching_run_none _ (hc.trans hcache)]
              refine evalDistEq_map_bind_left _ _ _ _ ?_
              have hrun : (privateH (W := W) input).run (hl, longOnly xshort xc) =
                  (fun answer => (answer, (hl.cacheQuery input answer, longOnly xshort xc))) <$>
                    (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput) := by
                change (match hl input with
                  | some answer => pure (answer, (hl, longOnly xshort xc))
                  | none => _) = _
                rw [hcache]
              simp only [hrun, romImpl_run'_map_bind, romImpl_run'_liftProb_bind,
                joinCache_cacheQuery_inl, merge_cacheQuery_long hs hl hshort]
              refine EvalDistEq.trans (EvalDistEq.bind_right _ fun answer =>
                ih answer hs (hl.cacheQuery input answer) xc) ?_
              exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      · -- an XOF query
        have hright : ∀ tbl : XTable xshort W,
            runAbsorbed xshort dummy (shortExt xshort xc tbl)
              (liftM ((World2 W).query (.inr (.inr input))) >>= next) (hl, longOnly xshort xc) hs =ᵈ
            (simulateQ HashSpec.romImpl ((xAnswer xshort (shortExt xshort xc tbl) input).run
              (hl, longOnly xshort xc) >>= fun result =>
                (simulateQ (absorbW xshort dummy (shortExt xshort xc tbl)) (next result.1)).run'
                  result.2)).run' hs :=
          fun tbl => evalDist_runAbsorbed_x xshort dummy _ input next _ hs
        refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ hright).symm
        change ((randomOracle (spec := Ro2 W) (.inr input)).run (joinCache (merge hs hl) xc) >>= _) =ᵈ _
        have hc : joinCache (merge hs hl) xc (.inr input) = xc input := rfl
        by_cases hshort : xshort input
        · have hx : ∀ tbl : XTable xshort W, (xAnswer xshort (shortExt xshort xc tbl) input).run
              (hl, longOnly xshort xc) = pure (shortExt xshort xc tbl ⟨input, hshort⟩, (hl, longOnly xshort xc)) :=
            fun tbl => by simp only [xAnswer, dite_eq_left hshort, StateT.run_pure]
          simp only [hx, pure_bind]
          cases hcache : xc input with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ (hc.trans hcache), pure_bind]
              refine (ih answer hs hl xc).trans (EvalDistEq.bind_right _ fun tbl => ?_)
              simp only [shortExt, hcache, Option.getD_some]
              exact EvalDistEq.rfl
          | none =>
              rw [QueryImpl.withCaching_run_none _ (hc.trans hcache)]
              refine evalDistEq_map_bind_left _ _ _ _ ?_
              simp only [joinCache_cacheQuery_inr]
              let ψ : XTable xshort W → ProbComp α := fun tbl =>
                runAbsorbed xshort dummy (shortExt xshort xc tbl)
                  (next (shortExt xshort xc tbl ⟨input, hshort⟩)) (hl, longOnly xshort xc) hs
              change _ =ᵈ (($ᵗ XTable xshort W) >>= ψ)
              have hupdate : ∀ (answer : W) (tbl : XTable xshort W),
                  runAbsorbed xshort dummy (shortExt xshort (xc.cacheQuery input answer) tbl) (next answer)
                    (hl, longOnly xshort (xc.cacheQuery input answer)) hs =
                    ψ (Function.update tbl ⟨input, hshort⟩ answer) := by
                intro answer tbl
                simp only [ψ, shortExt_cacheQuery_short xshort xc tbl hshort hcache answer,
                  longOnly_cacheQuery_short xshort xc hshort answer]
                congr 2
                simp [shortExt, hcache]
              refine EvalDistEq.trans (my := ($ᵗ W : ProbComp W) >>= fun answer =>
                ($ᵗ XTable xshort W) >>= fun tbl => ψ (Function.update tbl ⟨input, hshort⟩ answer)) ?_ ?_
              · refine EvalDistEq.bind_right _ fun answer => ?_
                refine (ih answer hs hl (xc.cacheQuery input answer)).trans ?_
                simp only [hupdate, EvalDistEq.refl]
              · calc (($ᵗ W : ProbComp W) >>= fun answer => ($ᵗ XTable xshort W) >>= fun tbl =>
                      ψ (Function.update tbl ⟨input, hshort⟩ answer))
                    = ((($ᵗ W : ProbComp W) >>= fun answer => ($ᵗ XTable xshort W) >>= fun tbl =>
                        pure (Function.update tbl ⟨input, hshort⟩ answer)) >>= ψ) := by
                      simp only [bind_assoc, pure_bind]
                  _ =ᵈ (($ᵗ XTable xshort W) >>= ψ) :=
                      (uniformSample_bind_update_evalDistEq (D := XIn xshort) (R := W)
                        ⟨input, hshort⟩).bind_left ψ
        · have hlong : longOnly xshort xc input = xc input := by
            simp only [longOnly, QueryCache.ofFn_apply, hshort, ↓reduceIte]
          cases hcache : xc input with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ (hc.trans hcache), pure_bind]
              have hx : ∀ tbl : XTable xshort W, (xAnswer xshort (shortExt xshort xc tbl) input).run
                  (hl, longOnly xshort xc) = pure (answer, (hl, longOnly xshort xc)) := by
                intro tbl
                simp only [xAnswer, dite_eq_right hshort]
                change (match (longOnly xshort xc) input with
                  | some answer => pure (answer, (hl, longOnly xshort xc))
                  | none => _) = _
                rw [hlong, hcache]
              simp only [hx, pure_bind]
              exact ih answer hs hl xc
          | none =>
              rw [QueryImpl.withCaching_run_none _ (hc.trans hcache)]
              refine evalDistEq_map_bind_left _ _ _ _ ?_
              have hx : ∀ tbl : XTable xshort W, (xAnswer xshort (shortExt xshort xc tbl) input).run
                  (hl, longOnly xshort xc) =
                  (fun answer => (answer, (hl, (longOnly xshort xc).cacheQuery input answer))) <$>
                    (liftM ($ᵗ W : ProbComp W) : OracleComp OracleWorld W) := by
                intro tbl
                simp only [xAnswer, dite_eq_right hshort]
                change (match (longOnly xshort xc) input with
                  | some answer => pure (answer, (hl, longOnly xshort xc))
                  | none => _) = _
                rw [hlong, hcache]
              simp only [hx, romImpl_run'_map_bind, romImpl_run'_liftProb_bind, joinCache_cacheQuery_inr]
              refine EvalDistEq.trans (EvalDistEq.bind_right _ fun answer =>
                ih answer hs hl (xc.cacheQuery input answer)) ?_
              simp only [shortExt_cacheQuery_long xshort xc _ hshort, longOnly_cacheQuery_long xshort xc hshort]
              exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- From empty caches. -/
theorem evalDist_absorb_empty {α : Type} (comp : OracleComp (World2 W) α) :
    (simulateQ (Ro2 W).romImpl comp).run' ∅ =ᵈ
      (($ᵗ XTable xshort W) >>= fun tbl => runAbsorbed xshort dummy tbl comp (∅, ∅) ∅) := by
  have hjoin : (∅ : QueryCache (Ro2 W)) = joinCache (merge ∅ ∅) ∅ := by
    refine QueryCache.ext fun input => ?_
    rcases input with input | input <;> simp [joinCache, merge]
  have hlong : longOnly xshort (∅ : QueryCache (XSpec W)) = ∅ := by
    refine QueryCache.ext fun input => ?_
    simp only [longOnly, QueryCache.ofFn_apply]
    split <;> rfl
  rw [hjoin]
  refine (evalDist_absorb xshort dummy comp ∅ ∅ ∅).trans ?_
  rw [hlong]
  exact EvalDistEq.rfl

end Absorb

end FORS.Security.TwoOracle
