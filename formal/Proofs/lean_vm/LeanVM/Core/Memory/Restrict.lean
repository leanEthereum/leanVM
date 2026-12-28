/-
  LeanVM.Core.Memory.Restrict

  A reader restricted to a region, and the loads of a tree valid on it: they read the region; a
  pure function's tree reads what its memory holds, so it is placed anywhere.
-/

module

public import LeanVM.Core.Memory.Regions

/-!
# Restricted readers

`restrict rd S` reads `rd` at the addresses `g^i` with `S i` and nothing elsewhere. A tree valid on
a reader that reads nothing outside `R` loads from `R` only (`loadsR_of_supp`), so a relation proved
on the restriction of a memory to the regions a function's honest words lie in is a relation loading
from those regions (`relIn_of_rel_supp`). A pure function's valid tree reads what its memory holds,
so its relation on such a reader is placed anywhere, of one size, on every memory extending it. Also
the `filterMap`s of events over appends (`calls_append`, `allocs_append`, ...).
-/

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

open Classical in
/-- `rd` at the addresses `g^i` with `S i`, nothing elsewhere. -/
noncomputable def restrict (rd : Reader) (S : ℕ → Prop) : Reader := fun A =>
  if ∃ i, A = addressOfIndex i ∧ S i then rd A else none

theorem restrict_supp {rd : Reader} {S : ℕ → Prop} {A : K} {v : E} (h : restrict rd S A = some v) :
    ∃ i, A = addressOfIndex i ∧ S i := by
  unfold restrict at h
  split at h
  · assumption
  · exact absurd h (by simp)

theorem restrict_of {rd : Reader} {S : ℕ → Prop} {A : K} (h : ∃ i, A = addressOfIndex i ∧ S i) :
    restrict rd S A = rd A := by
  unfold restrict; simp only [h, ↓reduceIte]

theorem loadHolds_restrict {rd : Reader} {S : ℕ → Prop} {p : E} {k : ℕ} {v : E}
    (h : LoadHolds rd p k v) (hS : ∃ i, p.limb 0 * addressOfIndex k = addressOfIndex i ∧ S i) :
    LoadHolds (restrict rd S) p k v :=
  ⟨h.1, by rw [restrict_of hS]; exact h.2⟩

section Supp

variable {P : Core.Program} {rd : Reader} {R : ℕ → Prop}

theorem loads_of_supp (hR : ∀ A v, rd A = some v → ∃ i, A = addressOfIndex i ∧ R i) {σ : Val} {es :
    List Ev}
    (hes : ∀ e ∈ es, e.Holds rd σ) : ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ R i := by
  intro A hA
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  rcases e with ⟨_ | _ | _ | _ | ⟨d, p, off⟩⟩ | _ | _ | _ <;>
    simp only [Ev.loadAddr?, Option.some.injEq, reduceCtorEq] at hea
  subst hea
  exact hR _ _ (hes _ he).2

mutual
/-- **A tree valid on a reader that reads nothing outside `R` loads from `R`.** -/
theorem loadsR_of_supp (hR : ∀ A v, rd A = some v → ∃ i, A = addressOfIndex i ∧ R i) :
    ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets → t.LoadsR P R
  | .node f σ bufs kids, _, _, ⟨fn, hf, _, es, vs, hw, _, hes, hk⟩ => by
      rw [Tree.LoadsR, events_node hf hw]
      exact ⟨loads_of_supp hR hes, loadsRKids_of_supp hR kids σ (calls es) hk⟩
  | .phantom .., _, _, h => h.elim

/-- `loadsR_of_supp` for the callees. -/
theorem loadsRKids_of_supp (hR : ∀ A v, rd A = some v → ∃ i, A = addressOfIndex i ∧ R i) :
    ∀ (ks : List Tree) (σ : Val) (cs : List Call), Tree.KidsValid P rd σ cs ks → Tree.LoadsRKids P R ks
  | [], _, _, _ => by rw [Tree.LoadsRKids]; trivial
  | k :: ks, σ, c :: cs, ⟨_, hc, hks⟩ => by
      rw [Tree.LoadsRKids]
      refine ⟨?_, loadsRKids_of_supp hR ks σ cs hks⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact loadsR_of_supp hR k hc
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
        rw [Tree.LoadsR]; trivial
  | _ :: _, _, [], h => h.elim
end

/-- **A relation on a reader that reads nothing outside `R` loads from `R`.** -/
theorem relIn_of_rel_supp (hP : P.Wf) (hR : ∀ A v, rd A = some v → ∃ i, A = addressOfIndex i ∧ R i)
    {f : FnId} {args rets : List E} (h : P.Rel rd f args rets) : P.RelIn rd R f args rets := by
  obtain ⟨t, hn, hv, hb⟩ := Program.Rel.tree hP h
  exact ⟨t, hn, hv, hb, loadsR_of_supp hR t hv⟩

theorem restrict_supp' (rd : Reader) (S : ℕ → Prop) :
    ∀ A v, restrict rd S A = some v → ∃ i, A = addressOfIndex i ∧ S i :=
  fun _ _ h => restrict_supp h

end Supp

/-! ## Events -/

theorem allocs_append (σ : Val) (a b : List Ev) : allocs σ (a ++ b) = allocs σ a ++ allocs σ b :=
  List.filterMap_append
theorem allocDsts_append (a b : List Ev) : allocDsts (a ++ b) = allocDsts a ++ allocDsts b :=
  List.filterMap_append
theorem addrs_append (a b : List Ev) : addrs (a ++ b) = addrs a ++ addrs b := List.filterMap_append
theorem calls_append (a b : List Ev) : calls (a ++ b) = calls a ++ calls b := List.filterMap_append
theorem loadAddrs_append (σ : Val) (a b : List Ev) : loadAddrs σ (a ++ b) = loadAddrs σ a ++ loadAddrs σ b :=
  List.filterMap_append

end
end LeanVM.Core.Memory
