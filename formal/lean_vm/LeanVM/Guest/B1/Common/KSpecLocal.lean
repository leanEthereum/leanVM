/-
  LeanVM.Guest.B1.Common.KSpecLocal

  A spec decoration over every heap for a tree no token of which crosses a node or the heap: one node at a time.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
public import LeanVM.Guest.Budget.Kids

/-!
# Decorations node by node

When no token value of a node is a parameter, a returned value or a load's destination, `Tree.KSpec`'s edge clauses
are local to the node: `NodeK P tk f σ` gives the node a state for each token value (`KNode`, no free `KECCAK`)
whose copies keep it. A valid tree every node of which is `NodeK` is decorated over every heap, whatever the
states of its parameters and returns (`Tree.KSpecAll`, `Tree.KSpec.of_local`). `every_of_nodeHonest`: a node of
honest shape satisfies `Every Q` from its own `Q` and its callees' predicates.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **A node decorated on its own**: a state for each token value making the node `KNode` without free entries, no
parameter, returned value or load destination a token value, a copy of a token of its source's state. -/
def NodeK (P : Core.Program) (tk : FnId → V → Bool) (f : FnId) (σ : Val) : Prop :=
  ∃ sp : V → KeccakState, KNode P tk f σ sp [] ∧ ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    (∀ p ∈ fn.params, tk f p = false) ∧ (∀ p ∈ vs, tk f p = false) ∧
    (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
    (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = false)

/-- **Decorated over every heap**, whatever the states of its token parameters and returns. -/
def Tree.KSpecAll (P : Core.Program) (tk : FnId → V → Bool) (t : Tree) : Prop :=
  ∀ H : K → KeccakState, ∃ d, ∀ ins outs, t.KSpec P tk H d ins outs

variable {P : Core.Program} {tk : FnId → V → Bool} {rdm : Reader}

/-- A node without token values, `KNode` without states, is decorated on its own. -/
theorem NodeK.of_none {f : FnId} {σ : Val} (htk : ∀ v, tk f v = false)
    (hn : KNode P tk f σ (fun _ => zeroState) []) : NodeK P tk f σ :=
  ⟨fun _ => zeroState, hn, fun _ _ _ _ _ => ⟨fun _ _ => htk _, fun _ _ => htk _, fun _ _ _ h => by simp [htk] at h,
    fun _ _ _ _ => htk _⟩⟩

mutual
/-- **A valid tree whose nodes are decorated on their own is decorated over every heap.** -/
theorem Tree.KSpec.of_local : ∀ (t : Tree) {args rets : List E}, t.Valid P rdm args rets →
    t.Every (NodeK P tk) → t.KSpecAll P tk
  | .node f σ b ks, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩, hE, H => by
    rw [Tree.every_node] at hE
    obtain ⟨⟨sp, hn, hl⟩, hk⟩ := hE
    obtain ⟨hp, hr, hc, hld⟩ := hl fn es vs hf hw
    obtain ⟨ds, hds⟩ := Tree.KSpec.of_localKids (calls es) ks hkv hk H
    refine ⟨.node sp [] ds, fun ins outs => ?_⟩
    rw [Tree.KSpec]
    refine ⟨hn, fn, es, vs, hf, hw, fun i p hi ht => ?_, fun i p hi ht => ?_, hc, fun x p off hx ht => ?_,
      hds sp⟩
    · rw [hp p (List.mem_of_getElem? hi)] at ht; cases ht
    · rw [hr p (List.mem_of_getElem? hi)] at ht; cases ht
    · rw [hld x p off hx] at ht; cases ht
  | .phantom .., _, _, hv, _, _ => hv.elim

/-- `Tree.KSpec.of_local` of the callees, whatever their caller's states. -/
theorem Tree.KSpec.of_localKids {σ : Val} : ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rdm σ cs ks →
    Tree.EveryKids (NodeK P tk) ks → ∀ H : K → KeccakState, ∃ ds, ∀ sp, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], _, _, _ => ⟨[], fun _ => by rw [Tree.KSpecKids]; trivial⟩
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hE, H => by
    rw [Tree.EveryKids] at hE
    obtain ⟨ds, hds⟩ := Tree.KSpec.of_localKids cs ks hv hE.2 H
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      obtain ⟨d, hd⟩ := Tree.KSpec.of_local k hkv hE.1 H
      exact ⟨d :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun _ => hd _ _, hds sp⟩⟩
    · exact ⟨KDec.none :: ds, fun sp => by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds sp⟩⟩
  | [], _ :: _, hv, _, _ => hv.elim
  | _ :: _, [], hv, _, _ => hv.elim
end

/-- The callees of honest shape satisfy `Every Q`: an entered one from its predicate and validity. -/
theorem everyKids_of_kidsT_ex {Q : FnId → Val → Prop} {σ : Val} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree), cs.length ≤ Ts.length →
      Tree.KidsValid P rdm σ cs ks → KidsT cs Ts ks →
      (∀ T ∈ Ts, ∀ k args rets, T k → k.Valid P rdm args rets → k.Every Q) → Tree.EveryKids Q ks
  | [], _, [], _, _, _, _ => by rw [Tree.EveryKids]; trivial
  | c :: cs, T :: Ts, k :: ks, hl, ⟨_, hkv, hv⟩, ⟨hT, hTs⟩, hQ => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_of_kidsT_ex cs Ts ks (by simpa using hl) hv hTs fun T' h =>
      hQ T' (List.mem_cons_of_mem _ h)⟩
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      exact hQ T List.mem_cons_self k _ _ (hT ht) hkv
    · simp only [ht] at hkv
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hkv
      exact Tree.every_phantom
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | [], _, _ :: _, _, hv, _, _ => hv.elim
  | _ :: _, _ :: _, [], _, hv, _, _ => hv.elim

/-- **A valid node of honest shape satisfies `Every Q`** from its own `Q` and its callees' predicates. -/
theorem every_of_nodeHonest {f : FnId} {Qn : Val → Prop} {cs : Val → List Call} {bs : Val → List ℕ}
    {Ts : List (Tree → Prop)} {Q : FnId → Val → Prop} {t : Tree} {args rets : List E}
    (h : Budget.NodeHonest P f Qn cs bs Ts t) (hv : t.Valid P rdm args rets) (hq : ∀ σ, Qn σ → Q f σ)
    (hk : ∀ T ∈ Ts, ∀ k args rets, T k → k.Valid P rdm args rets → k.Every Q) : t.Every Q := by
  obtain ⟨σ, ks, rfl, hQ, hc, hl, hkt⟩ := h
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [hc fn es vs hf hw] at hkv
  exact Tree.every_node.mpr ⟨hq σ hQ, everyKids_of_kidsT_ex _ Ts ks hl hkv hkt hk⟩


/-- **Every node of a valid tree runs a path holding on its memory.** -/
theorem every_paths {t : Tree} {args rets : List E} (hv : t.Valid P rdm args rets) :
    t.Every fun f σ => ∀ fn, P.find? f = some fn → ∃ es vs, walk σ fn.body = .ret es vs ∧ ∀ e ∈ es, e.Holds rdm σ :=
  every_of_everyIn (S := fun _ => True) (fun _ _ fn hf => ⟨fun _ _ => trivial, fun σ es vs hw hes fn' hf' => by
    rw [hf] at hf'
    cases hf'
    exact ⟨es, vs, hw, hes⟩⟩) t hv trivial

/-- **The callees satisfy `Every Q`** when each entered one does, from its call's function and argument words. -/
theorem everyKids_of_calls {Q : FnId → Val → Prop} {σ : Val} :
    ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rdm σ cs ks →
      (∀ c ∈ cs, c.taken = true → ∀ (k : Tree) rets, k.name = c.f → k.Valid P rdm (c.args.map σ) rets → k.Every Q) →
      Tree.EveryKids Q ks
  | [], [], _, _ => by rw [Tree.EveryKids]; trivial
  | c :: cs, k :: ks, ⟨hn, hkv, hv⟩, hQ => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_of_calls cs ks hv fun c' h => hQ c' (List.mem_cons_of_mem _ h)⟩
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      exact hQ c List.mem_cons_self ht k _ hn hkv
    · simp only [ht] at hkv
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hkv
      exact Tree.every_phantom
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim

end

end LeanVM.Guest.Memory
