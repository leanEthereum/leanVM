module

public import X86.Pilot.NodeAggModel

/-!
# `Node::__aggregate_with`'s model: what its success gives

From `run F G I` being a value (the contract's `Pre.ok`): the rate in range, at most sixteen children, every point of
`vars` coordinates, every child's lists sorted, both plans made (`ok_rate` to `ok_plans`). Each refutes the error
exits of a step.
-/

namespace X86.Pilot.NodeAggModel

@[expose] public section

theorem guard_bind {p : Prop} [Decidable p] {α : Type} {f : Unit → Option α}
    (h : ((guard p : Option Unit).bind f).isSome) : p ∧ (f ()).isSome := by
  unfold guard at h
  split at h
  · exact ⟨‹p›, h⟩
  · exact (Bool.false_ne_true h).elim

theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} (h : (o.bind f).isSome) :
    ∃ a, o = some a ∧ (f a).isSome := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

variable {F : Fns} {G : Guest} {I : In}

theorem ok_rate (h : (run F G I).isSome) : 1 ≤ I.rate ∧ I.rate ≤ 4 := by
  unfold run at h
  exact (guard_bind h).1

theorem ok_count (h : (run F G I).isSome) : I.children.length ≤ 16 := by
  unfold run at h
  exact (guard_bind (guard_bind h).2).1

theorem ok_points (h : (run F G I).isSome) : ∀ c ∈ I.children, c.point.length = vars I := fun c hc => by
  unfold run at h
  have h3 := (guard_bind (guard_bind (guard_bind h).2).2).1
  simpa using List.all_eq_true.mp h3 c hc

theorem ok_sorted (h : (run F G I).isSome) : ∀ c ∈ I.children, sorted c.xmss = true ∧ sorted c.sphincs = true :=
  fun c hc => by
    unfold run at h
    have h4 := (guard_bind (guard_bind (guard_bind (guard_bind h).2).2).2).1
    simpa using List.all_eq_true.mp h4 c hc

theorem ok_plans (h : (run F G I).isSome) : (F.plan I.xmss (I.children.map (·.xmss))).isSome ∧
    (F.plan I.sphincs (I.children.map (·.sphincs))).isSome := by
  unfold run at h
  obtain ⟨rx, hx, h5⟩ := bind_some (guard_bind (guard_bind (guard_bind (guard_bind h).2).2).2).2
  obtain ⟨rs, hs, -⟩ := bind_some h5
  exact ⟨by rw [hx]; rfl, by rw [hs]; rfl⟩

end

end X86.Pilot.NodeAggModel
