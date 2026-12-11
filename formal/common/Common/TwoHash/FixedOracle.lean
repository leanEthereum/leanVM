module

public import Common.TwoHash.Signature
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-! # Conditioning a two-oracle game on its second oracle -/

public section
namespace Common.TwoHash
open OracleComp OracleSpec

variable {A B α : Type} [SampleableType A] [SampleableType B]

/-- Answer the second hash with a fixed function, preserving private coins and queries
to the first hash. -/
@[expose] def fixSecond (g : List UInt8 → B) :
    QueryImpl (World A B) (OracleComp (unifSpec + (List UInt8 →ₒ A)))
  | .inl n => (unifSpec + (List UInt8 →ₒ A)).query (.inl n)
  | .inr (.inl x) => hq x
  | .inr (.inr y) => pure (g y)

private def covered (d : (List UInt8 →ₒ B).QueryCache) (g : List UInt8 → B)
    (q : (World A B).Domain) : Prop :=
  match q with
  | .inr (.inr y) => d y = some (g y)
  | _ => True

private theorem run_fixed (P : OracleComp (World A B) α) (g : List UInt8 → B)
    (c : (List UInt8 →ₒ A).QueryCache) (d : (List UInt8 →ₒ B).QueryCache)
    (full : AllQueriesSatisfy P (covered (A := A) d g)) :
    (simulateQ (RoSpec A B).romImpl P).run' (QueryCache.addEquiv _ _ (c,d)) =
      (simulateQ (List UInt8 →ₒ A).romImpl (simulateQ (fixSecond g) P)).run' c := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure v => simp
  | query_bind t k ih =>
    obtain ⟨known, tail⟩ := (allQueriesSatisfy_query_bind_iff ..).mp full
    rw [StateT.run'_eq, StateT.run'_eq]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with n | (x | y)
    · simp only [fixSecond, simulateQ_spec_query, roSim.run_apply_inl, bind_map_left]
      exact bind_congr fun u ↦ ih u c (tail u)
    · simp only [fixSecond, run_hq, romImpl_inr_run, roStep_addEquiv_inl, bind_map_left]
      exact bind_congr fun z ↦ ih z.1 z.2 (tail z.1)
    · change d y = some (g y) at known
      simp only [fixSecond, simulateQ_pure, StateT.run_pure, pure_bind, romImpl_inr_run,
        roStep_addEquiv_inr, roStep_of_some known, map_pure]
      exact ih (g y) c (tail _)

/-- A probability bound valid for every fixed second hash holds for a pair of independent
lazy random oracles. Only the finite set of second-hash inputs reachable by the program is
sampled. Private coins and the state of the first oracle are preserved. -/
theorem pr_le_of_fixed_second (P : OracleComp (World A B) α) (event : α → Prop) (b : ENNReal)
    (each : ∀ g : List UInt8 → B,
      Pr{let z ← (simulateQ (List UInt8 →ₒ A).romImpl (simulateQ (fixSecond g) P)).run' ∅}[event z] ≤ b) :
    Pr{let z ← (simulateQ (RoSpec A B).romImpl P).run' ∅}[event z] ≤ b := by
  classical
  let : ∀ t, Finite ((World A B).Range t) := fun t ↦ by
    rcases t with n | (x | y)
    · exact inferInstanceAs (Finite (Fin (n+1)))
    · exact inferInstanceAs (Finite A)
    · exact inferInstanceAs (Finite B)
  let all := possibleQueryKeys P
  let ys := all.toList.filterMap fun t ↦ match t with
    | .inr (.inr y) => some y
    | _ => none
  have visit (todo : List (List UInt8)) (d : (List UInt8 →ₒ B).QueryCache)
      (contains : ∀ y, Sum.inr (Sum.inr y) ∈ all → y ∈ todo ∨ (d y).isSome) :
      Pr{let z ← (simulateQ (RoSpec A B).romImpl P).run' (QueryCache.addEquiv _ _ ((∅ : (List UInt8 →ₒ A).QueryCache),d))}[event z] ≤ b := by
    induction todo generalizing d with
    | nil =>
      let g := fun y ↦ (d y).getD (Classical.choice (inferInstance : Nonempty B))
      apply le_trans _ (each g)
      rw [run_fixed P g _ d]
      apply (allQueriesSatisfy_possibleQueryKeys P).mono
      rintro (n|x|y) ht
      · trivial
      · trivial
      · have some : (d y).isSome := (contains y ht).resolve_left (by simp)
        unfold covered g
        cases h : d y <;> simp_all
    | cons y rest ih =>
      let c := QueryCache.addEquiv _ _ ((∅ : (List UInt8 →ₒ A).QueryCache),d)
      rw [← (run'_hq_bind_evalDistEq (.inr y) P c).prEvent_eq event]
      rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, run_hq, roStep_addEquiv_inr,
        bind_map_left, map_bind]
      apply prEvent_bind_le_of_forall_le_of_support
      rintro ⟨v,d'⟩ hv
      obtain ⟨keep, cached⟩ := le_of_mem_support_roStep _ _ hv
      apply ih d'
      intro z hz
      rcases contains z hz with mem | has
      · rcases List.mem_cons.mp mem with eq | later
        · subst z
          exact Or.inr (Option.isSome_iff_exists.mpr ⟨v, cached⟩)
        · exact Or.inl later
      · obtain ⟨val,hval⟩ := Option.isSome_iff_exists.mp has
        exact Or.inr (Option.isSome_iff_exists.mpr ⟨val, keep hval⟩)
  rw [← QueryCache.addEquiv_empty]
  apply visit ys ∅
  intro y hy
  left
  exact List.mem_filterMap.mpr ⟨.inr (.inr y), Finset.mem_toList.mpr hy, rfl⟩

end Common.TwoHash
end
