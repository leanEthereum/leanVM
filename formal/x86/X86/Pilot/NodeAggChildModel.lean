module

public import X86.Pilot.NodeAggFacts

/-!
# `Node::__aggregate_with`'s model: each child's carried claim

From `run F G I` being a value: the carried claims' sums, the carried claims and the statements are values
(`ok_carried`), and child `i`'s entries are its callees' values (`mapM_some`).
-/

namespace X86.Pilot.NodeAggModel

@[expose] public section

/-- A `mapM` that is a value: as long as the input, each entry the function's value. -/
theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      r.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, r[i]? = some b ∧ f a = some b
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i a ha => by simp at ha⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, pure] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp at h
      | some bs =>
        rw [hl] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hi⟩ := mapM_some hl
        refine ⟨by simp [hlen], fun i x hx => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨b, rfl, hfa⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact hi i x hx

theorem bind_isSome {α β : Type} {o : Option α} {f : α → Option β} (h : (o.bind f).isSome) :
    ∃ a, o = some a ∧ (f a).isSome := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

variable {F : Fns} {G : Guest} {I : In}

/-- **The carried claims' sums, the carried claims and the statements are values.** -/
theorem ok_carried (h : (run F G I).isSome) :
    ∃ ss cs ps, cSums F I = some ss ∧ cClaims F I ss = some cs ∧ cPis F I cs = some ps := by
  unfold run at h
  obtain ⟨rx, -, h5⟩ := bind_some (guard_bind (guard_bind (guard_bind (guard_bind h).2).2).2).2
  obtain ⟨rs, -, h6⟩ := bind_some h5
  obtain ⟨ss, hss, h7⟩ := bind_isSome (guard_bind (guard_bind h6).2).2
  obtain ⟨cs, hcs, h8⟩ := bind_isSome h7
  obtain ⟨ps, hps, -⟩ := bind_isSome h8
  exact ⟨ss, cs, ps, hss, hcs, hps⟩

/-- **Child `i`'s carried claim**: its sums `bytecode_sums` of its point, its value `from_sums` of them, its statement
`statement_digest` of its claims, root and carried claim. -/
theorem ok_child (h : (run F G I).isSome) {i : Nat} {c : ChildV} (hc : I.children[i]? = some c) :
    ∃ s v p, ((cSums F I).getD [])[i]? = some s ∧ F.sums I.table c.point = some s ∧
      ((cClaims F I ((cSums F I).getD [])).getD [])[i]? = some (c.point, v) ∧ F.value c.point s = some v ∧
      ((cPis F I ((cClaims F I ((cSums F I).getD [])).getD [])).getD [])[i]? = some p ∧
      F.digest I.iv c.xmss c.sphincs c.da (c.point, v) = some p := by
  obtain ⟨ss, cs, ps, hss, hcs, hps⟩ := ok_carried h
  rw [hss, Option.getD_some, hcs, Option.getD_some, hps, Option.getD_some]
  obtain ⟨s, e1, f1⟩ := (mapM_some hss).2 i c hc
  have hz : (I.children.zip ss)[i]? = some (c, s) := List.getElem?_zip_eq_some.mpr ⟨hc, e1⟩
  obtain ⟨b, e2, f2⟩ := (mapM_some hcs).2 i _ hz
  dsimp only at f2
  cases hv : F.value c.point s with
  | none => rw [hv] at f2; simp at f2
  | some v =>
    rw [hv] at f2
    simp only [Option.map_some, Option.some.injEq] at f2
    subst f2
    have hz2 : (I.children.zip cs)[i]? = some (c, (c.point, v)) := List.getElem?_zip_eq_some.mpr ⟨hc, e2⟩
    obtain ⟨p, e3, f3⟩ := (mapM_some hps).2 i _ hz2
    exact ⟨s, v, p, e1, f1, e2, hv, e3, f3⟩

end

end X86.Pilot.NodeAggModel
