module

public import Common.RomComm
import Common.FreshTable
public import Common.Signature
public import Common.WithHash

/-!
# Shared hash queries with installed answers

Serving the installed entries directly and sending misses to a shared lazy hash oracle
reproduces a run from a prefilled cache. Restoring the installed entries in the backing
cache recovers the complete final cache as well as the returned value.
-/

public section
namespace LeanXmss.ProgrammedChains
open Common Common.SufCma HashSig OracleSpec OracleComp

/-- Priority lookup of installed entries over a backing lazy-oracle cache. -/
@[expose] def overlay (table : HashInput → Option HashOutput) (c : HashSpec.QueryCache) : HashSpec.QueryCache :=
  QueryCache.ofFn fun x ↦ (table x).orElse (fun _ ↦ c x)

/-- Coin queries pass through. At a physical hash query the handler returns the installed
raw answer when present, otherwise issuing the same physical query to the backing oracle. -/
@[expose] def withInstalled (table : HashInput → Option HashOutput) : QueryImpl World (OracleComp World) :=
  fun t ↦ match t with
    | .inl n => liftM (World.query (.inl n))
    | .inr x => match table x with
      | some a => pure a
      | none => hq x

private theorem overlay_update (table : HashInput → Option HashOutput) (c : HashSpec.QueryCache)
    (x : HashInput) (miss : table x = none) (z : HashOutput) :
    (overlay table c).cacheQuery x z = overlay table (c.cacheQuery x z) := by
  ext y v
  by_cases same : y = x
  · subst y
    simp [overlay, miss]
  · simp [overlay, QueryCache.cacheQuery_of_ne _ _ same]

/-- Exact simulation for every client, including its private coins and observations of
the complete cache by its continuation. -/
theorem run_withInstalled {α : Type} (table : HashInput → Option HashOutput)
    (client : OracleComp World α) (c : HashSpec.QueryCache) :
    (simulateQ HashSpec.romImpl client).run (overlay table c) =
      (fun z ↦ (z.1, overlay table z.2)) <$>
        (simulateQ HashSpec.romImpl (simulateQ (withInstalled table) client)).run c := by
  induction client using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    cases t with
    | inl n =>
      simp only [withInstalled, simulateQ_spec_query, roSim.run_apply_inl, bind_map_left]
      exact bind_congr fun a ↦ ih a c
    | inr x =>
      rw [romImpl_inr_run]
      cases hit : table x with
      | some v =>
        have entry : overlay table c x = some v := by simp [overlay, hit]
        simp only [roStep_of_some entry, pure_bind, withInstalled, hit, simulateQ_pure, StateT.run_pure]
        exact ih v c
      | none =>
        have entry : overlay table c x = c x := by simp [overlay, hit]
        simp only [withInstalled, hit, run_hq]
        cases old : c x with
        | some v =>
          simpa only [roStep_of_some (entry.trans old), roStep_of_some old, pure_bind] using ih v c
        | none =>
          simp only [roStep_of_none (entry.trans old), roStep_of_none old, bind_assoc, pure_bind]
          exact bind_congr fun v ↦ (overlay_update table c x hit v) ▸ ih v (c.cacheQuery x v)

/-- A layer associates each addressed input with the raw output at its index. -/
noncomputable def atInputs {J : Type} (keys : J → HashInput) (answers : J → HashOutput)
    (x : HashInput) : Option HashOutput := (Function.partialInv keys x).map answers

theorem atInputs_hit {J : Type} (keys : J → HashInput) (inj : Function.Injective keys)
    (answers : J → HashOutput) (j : J) : atInputs keys answers (keys j) = some (answers j) := by
  simp [atInputs, Function.partialInv_left inj]

theorem atInputs_miss {J : Type} (keys : J → HashInput) (answers : J → HashOutput) (x : HashInput)
    (avoid : ∀ j, x ≠ keys j) : atInputs keys answers x = none := by
  have miss : ¬ ∃ j, keys j = x := fun ⟨j,h⟩ ↦ avoid j h.symm
  simp [atInputs, Function.partialInv, miss]

private theorem cache_eq_overlay {J : Type} [Fintype J] (c : HashSpec.QueryCache)
    (keys : J → HashInput) (inj : Function.Injective keys) (answers : J → HashOutput) :
    cacheTable c keys answers = overlay (atInputs keys answers) c := by
  ext x w
  by_cases mem : ∃ j, keys j = x
  · obtain ⟨j,rfl⟩ := mem
    simp [overlay, atInputs_hit keys inj, cacheTable_apply c keys inj answers]
  · have avoid : ∀ j, x ≠ keys j := fun j eq ↦ mem ⟨j,eq.symm⟩
    simp [overlay, atInputs_miss keys answers x avoid, cacheTable_apply_of_not_mem c keys answers x avoid]

/-- Presampling a finite layer of fresh distinct inputs preserves the client's return law.
All subsequent client calls share the resulting raw answers. -/
theorem prepare_inputs {J α : Type} [Fintype J] [SampleableType (J → HashOutput)]
    (keys : J → HashInput) (inj : Function.Injective keys) (client : OracleComp World α)
    (c : HashSpec.QueryCache) (cold : ∀ j, c (keys j) = none) :
    (simulateQ HashSpec.romImpl client).run' c =ᵈ
      (do let x ← $ᵗ (J → HashOutput)
          (simulateQ HashSpec.romImpl client).run' (overlay (atInputs keys x) c)) := by
  let prep := queryTable (R := HashOutput) keys
  have h := evalDist_romImpl_prepend client (liftM prep : OracleComp World (J → HashOutput)) c
  have lift : simulateQ HashSpec.romImpl (liftM prep : OracleComp World (J → HashOutput)) =
      simulateQ randomOracle prep :=
    QueryImpl.simulateQ_liftComp_right_eq_of_apply _ _ (fun _ ↦ rfl) prep
  rw [lift] at h
  refine h.trans ((evalDist_queryTable_fresh _ inj c cold).bind_left _ |>.trans ?_)
  simp only [bind_map_left, cache_eq_overlay c keys inj]
  rfl

end LeanXmss.ProgrammedChains
end
