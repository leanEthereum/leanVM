module

public import Statement.HashSignatures
public import VCVio.OracleComp.QueryTracking.RandomOracle.Presampling
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# `sequenceFin` and tables of fresh queries

The statement's `sequenceFin` reads its result at an index directly, for compiled speed; the proofs
take it, and their own copies of it, in the form `Fin.cases head tail` (`sequenceFin_succ`).

Under the lazy random oracle, querying distinct inputs absent from the cache, one by one, draws
independent uniform outputs and records them with `cacheFin` (`run_sequenceFin_fresh`), and `n`
independent uniform draws are a uniform `Fin n` table (`evalDist_sequenceFin_uniform`). So
`queryTable inputs`, which queries every `inputs j` for `j` in a finite type, draws a uniform table
and records it with `cacheTable` (`evalDist_queryTable_fresh`).

In the random oracle model, running any computation first and continuing from its cache leaves the
output distribution of what follows unchanged (`evalDist_romImpl_prepend`).
-/

open OracleComp OracleSpec HashSig.OverPermutation

namespace Common

/-- `sequenceFin`'s result is `Fin.cases` of the first result and the rest's. -/
theorem sequenceFin_succ {m : Type → Type} [Monad m] {α : Type} {n : ℕ}
    (c : Fin (n + 1) → m α) :
    HashSig.OverPermutation.sequenceFin c = do
      let head ← c 0
      let tail ← HashSig.OverPermutation.sequenceFin fun index : Fin n => c index.succ
      return Fin.cases head tail := by
  simp only [HashSig.OverPermutation.sequenceFin]
  congr 1; funext head; congr 1; funext tail; congr 1; funext i
  induction i using Fin.cases <;> simp

/-- A value and a tuple of `count` values are a tuple of `count + 1` values. -/
def finHeadTailEquiv (α : Type) (count : Nat) : (α × (Fin count → α)) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.cases pair.1 pair.2
  invFun values := (values 0, fun index => values index.succ)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv values := by
    funext index
    cases index using Fin.cases <;> simp

/-- Two independent uniform draws are a uniform pair, whatever the pair's sampler. -/
theorem evalDist_independent_uniform_pair {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [SampleableType (α × β)] :
    (do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)) =ᵈ ($ᵗ (α × β)) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [SampleableType.prEvent_uniformSample_inst_irrel _ (instSampleableTypeProd α β) p,
    SampleableType.prEvent_uniformSample_prod]
  simp only [prEvent_norm]

variable {D R : Type} [DecidableEq D]

/-- `cache` with `inputs i` answered by `outputs i`, in index order. -/
def cacheFin : {n : Nat} → QueryCache (D →ₒ R) → (Fin n → D) → (Fin n → R) → QueryCache (D →ₒ R)
  | 0, cache, _, _ => cache
  | _ + 1, cache, inputs, outputs =>
      cacheFin (cache.cacheQuery (inputs 0) (outputs 0))
        (fun i => inputs i.succ) (fun i => outputs i.succ)

theorem cacheFin_apply_of_not_mem {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (outputs : Fin n → R) (input : D)
    (hinput : ∀ i, input ≠ inputs i) : cacheFin cache inputs outputs input = cache input := by
  induction n generalizing cache with
  | zero => rfl
  | succ n ih =>
      rw [cacheFin, ih _ _ _ (fun i => hinput i.succ)]
      exact QueryCache.cacheQuery_of_ne cache (outputs 0) (hinput 0)

theorem cacheFin_apply {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (hinj : Function.Injective inputs) (outputs : Fin n → R) (i : Fin n) :
    cacheFin cache inputs outputs (inputs i) = some (outputs i) := by
  induction n generalizing cache with
  | zero => exact i.elim0
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          rw [cacheFin, cacheFin_apply_of_not_mem]
          · exact QueryCache.cacheQuery_self _ _ _
          · intro j h
            exact Fin.succ_ne_zero j (hinj h).symm
      | succ i =>
          exact ih _ _ (fun _ _ h => Fin.succ_injective _ (hinj h)) _ i

section Sample

variable [SampleableType R]

/-- Distinct fresh inputs give independent uniform outputs and the cache that records them. -/
theorem run_sequenceFin_fresh {n : Nat} (inputs : Fin n → D)
    (hinj : Function.Injective inputs) (cache : QueryCache (D →ₒ R))
    (hfresh : ∀ i, cache (inputs i) = none) :
    (simulateQ randomOracle (sequenceFin fun i =>
      (liftM ((D →ₒ R).query (inputs i)) : OracleComp (D →ₒ R) R))).run cache =
      (do
        let outputs ← sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)
        pure (outputs, cacheFin cache inputs outputs)) := by
  induction n generalizing cache with
  | zero => simp only [sequenceFin, simulateQ_pure, StateT.run_pure, pure_bind, cacheFin]
  | succ n ih =>
      rw [sequenceFin_succ, sequenceFin_succ]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_none _ (hfresh 0)]
      simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_pure_comp, map_bind]
      change (($ᵗ R) >>= _) = (($ᵗ R) >>= _)
      apply bind_congr
      intro head
      have htail : ∀ i : Fin n, (cache.cacheQuery (inputs 0) head) (inputs i.succ) = none := by
        intro i
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh i.succ
        · intro h
          exact Fin.succ_ne_zero i (hinj h)
      rw [ih (fun i => inputs i.succ) (fun _ _ h => Fin.succ_injective _ (hinj h)) _ htail]
      simp only [bind_pure_comp, Functor.map_map, cacheFin]
      rfl

/-- `n` independent uniform draws are a uniform `Fin n` table. -/
theorem evalDist_sequenceFin_uniform [Fintype R] (n : Nat) :
    (sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ (Fin n → R)) := by
  classical
  induction n with
  | zero =>
      refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun values => ?_
      have heq : values = Fin.elim0 := funext fun i => i.elim0
      simp [sequenceFin, heq, Subsingleton.elim (default : Fin 0 → R) Fin.elim0,
        Finset.filter_singleton]
  | succ n ih =>
      rw [sequenceFin_succ]
      refine EvalDistEq.trans (my := finHeadTailEquiv R n <$> (do
          let head ← $ᵗ R
          let tail ← $ᵗ (Fin n → R)
          pure (head, tail))) ?_ ?_
      · simp only [map_bind, finHeadTailEquiv, Equiv.coe_fn_mk, bind_pure_comp]
        refine EvalDistEq.bind_right _ fun head => ?_
        simpa only [Functor.map_map] using ih.map (fun tail => (Fin.cases head tail : Fin (n + 1) → R))
      refine (evalDist_independent_uniform_pair.map _).trans ?_
      exact SampleableType.map_uniformSample_evalDistEq_of_bijective
        (α := R × (Fin n → R)) (β := Fin (n + 1) → R) (finHeadTailEquiv R n).bijective

end Sample

/-- A `Fin (card J)` table is a `J` table, through `Fintype.equivFin`. -/
noncomputable def finTableEquiv (J R : Type) [Fintype J] : (Fin (Fintype.card J) → R) ≃ (J → R) where
  toFun values j := values (Fintype.equivFin J j)
  invFun values i := values ((Fintype.equivFin J).symm i)
  left_inv values := by funext i; simp
  right_inv values := by funext j; simp

variable {J : Type} [Fintype J]

/-- `cache` with `inputs j` answered by `outputs j` for every `j`. -/
noncomputable def cacheTable (cache : QueryCache (D →ₒ R)) (inputs : J → D) (outputs : J → R) :
    QueryCache (D →ₒ R) :=
  cacheFin cache (fun i => inputs ((Fintype.equivFin J).symm i)) ((finTableEquiv J R).symm outputs)

theorem cacheTable_apply (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (hinj : Function.Injective inputs) (outputs : J → R) (j : J) :
    cacheTable cache inputs outputs (inputs j) = some (outputs j) := by
  have h := cacheFin_apply cache (fun i => inputs ((Fintype.equivFin J).symm i))
    (hinj.comp (Fintype.equivFin J).symm.injective) ((finTableEquiv J R).symm outputs)
    (Fintype.equivFin J j)
  rw [(Fintype.equivFin J).symm_apply_apply] at h
  simpa only [cacheTable, finTableEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using h

theorem cacheTable_apply_of_not_mem (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (outputs : J → R) (input : D) (hinput : ∀ j, input ≠ inputs j) :
    cacheTable cache inputs outputs input = cache input :=
  cacheFin_apply_of_not_mem _ _ _ _ (fun _ => hinput _)

/-- Query the random oracle at every `inputs j`. -/
noncomputable def queryTable (inputs : J → D) : OracleComp (D →ₒ R) (J → R) :=
  finTableEquiv J R <$> sequenceFin fun i =>
    (liftM ((D →ₒ R).query (inputs ((Fintype.equivFin J).symm i))) : OracleComp (D →ₒ R) R)

/-- On distinct inputs absent from the cache, `queryTable` draws a uniform table and records it. -/
theorem evalDist_queryTable_fresh [SampleableType R] [Fintype R] [SampleableType (J → R)]
    (inputs : J → D)
    (hinj : Function.Injective inputs)
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ j, cache (inputs j) = none) :
    (simulateQ randomOracle (queryTable inputs)).run cache =ᵈ
      ((fun outputs => (outputs, cacheTable cache inputs outputs)) <$> ($ᵗ (J → R))) := by
  classical
  rw [queryTable, simulateQ_map, StateT.run_map,
    run_sequenceFin_fresh (fun i => inputs ((Fintype.equivFin J).symm i))
      (fun _ _ h => (Fintype.equivFin J).symm.injective (hinj h)) cache (fun _ => hfresh _)]
  simp only [bind_pure_comp, Functor.map_map]
  refine ((evalDist_sequenceFin_uniform _).map _).trans (EvalDistEq.trans ?_
    ((SampleableType.map_uniformSample_evalDistEq_of_bijective (finTableEquiv J R).bijective).map _))
  rw [Functor.map_map]
  convert EvalDistEq.refl (_ <$> ($ᵗ (Fin (Fintype.card J) → R))) using 2
  funext outputs
  simp only [cacheTable, Equiv.symm_apply_apply]

/-- In the random oracle model, running `preparation` first and continuing from its cache leaves
the output distribution of `computation` unchanged. -/
theorem evalDist_romImpl_prepend [SampleableType R] {α β : Type} (computation : OracleComp (unifSpec + (D →ₒ R)) α)
    (preparation : OracleComp (unifSpec + (D →ₒ R)) β) (cache : QueryCache (D →ₒ R)) :
    (simulateQ (D →ₒ R).romImpl computation).run' cache =ᵈ
      ((simulateQ (D →ₒ R).romImpl preparation).run cache >>= fun result =>
        (simulateQ (D →ₒ R).romImpl computation).run' result.2) := by
  have h := RandomOraclePresampling.evalDist_prepend_prefix (QueryImpl.ofLift unifSpec ProbComp)
    preparation computation cache
  simp only [simulateQ_bind, StateT.run_bind, map_bind] at h
  exact h

end Common
