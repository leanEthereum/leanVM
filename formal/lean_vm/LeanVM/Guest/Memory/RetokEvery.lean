/-
  LeanVM.Guest.Memory.RetokEvery

  Node predicates and equations through the re-tokening: a predicate of every node kept when it holds
  of the re-chosen valuations (`every_retok`), the equations' addresses kept (`eqns_retok_addr`), and a
  valid tree's equations read back wherever its reader reads (`Tree.Valid.eqns_readR`).
-/

module

public import LeanVM.Guest.Memory.Retok

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W : ℕ → E}

/-! ## Node predicates -/

section Every

variable {Q Q' : FnId → Val → Prop}

/-- **A node predicate through the pass**: one holding at each re-chosen valuation where the other
holds at the valuation. -/
theorem every_flow (hQ : ∀ f σ ci, Q f σ → Q' f (tokVal tk W f σ ci)) :
    ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ), t.Every Q →
      ((t.flow P tk pc n H).t.toTree tk W).Every Q' := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H hx => ?_) (fun f σ pc n H _ => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (bufs := bufs)
      (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he]
    rw [Tree.every_node] at hx ⊢
    refine ⟨hQ f σ ci hx.1, ?_⟩
    have h2 := hx.2
    clear he hx
    induction hf with
    | nil => exact h2
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        rw [Tree.EveryKids] at h2 ⊢
        exact ⟨ih _ List.mem_cons_self pc' n' H' h2.1, ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk)) h2.2⟩
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := P) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc) (n := n) (H := H)
    rw [he]; exact Tree.every_phantom

/-- **A node predicate of the re-tokened tree**. -/
theorem every_retok (hQ : ∀ f σ ci, Q f σ → Q' f (tokVal tk W f σ ci)) {t : Tree} (h : t.Every Q) :
    (t.retok P tk W).Every Q' :=
  every_flow hQ t _ _ _ h

end Every

/-! ## Equations -/

section Eqns

variable {R : K × E → Prop}

mutual
/-- **The equations of a tree** satisfy what the equations of each node's path satisfy. -/
theorem eqns_of_every : ∀ t : Tree,
    t.Every (fun f σ => ∀ q ∈ evEqns σ ((Tree.node f σ [] []).events P), R q) → ∀ q ∈ t.eqns P, R q
  | .node f σ bufs kids, h, q, hq => by
    rw [Tree.every_node] at h
    rw [Tree.eqns, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h.1 q hq
    · exact eqnsKids_of_every kids h.2 q hq
  | .phantom .., _, q, hq => by rw [Tree.eqns] at hq; exact (List.not_mem_nil hq).elim

/-- `eqns_of_every` for the callees. -/
theorem eqnsKids_of_every : ∀ ks : List Tree,
    Tree.EveryKids (fun f σ => ∀ q ∈ evEqns σ ((Tree.node f σ [] []).events P), R q) ks →
      ∀ q ∈ Tree.eqnsKids P ks, R q
  | [], _, q, hq => by rw [Tree.eqnsKids] at hq; exact (List.not_mem_nil hq).elim
  | k :: ks, h, q, hq => by
    rw [Tree.EveryKids] at h
    rw [Tree.eqnsKids, List.mem_append] at hq
    rcases hq with hq | hq
    · exact eqns_of_every k h.1 q hq
    · exact eqnsKids_of_every ks h.2 q hq
end

mutual
/-- **Each node's path equations are the tree's.** -/
theorem every_of_eqns : ∀ t : Tree, (∀ q ∈ t.eqns P, R q) →
    t.Every (fun f σ => ∀ q ∈ evEqns σ ((Tree.node f σ [] []).events P), R q)
  | .node f σ bufs kids, h => by
    rw [Tree.every_node]
    refine ⟨fun q hq => h q (by rw [Tree.eqns]; exact List.mem_append_left _ hq), ?_⟩
    exact everyKids_of_eqns kids fun q hq => h q (by rw [Tree.eqns]; exact List.mem_append_right _ hq)
  | .phantom .., _ => Tree.every_phantom

/-- `every_of_eqns` for the callees. -/
theorem everyKids_of_eqns : ∀ ks : List Tree, (∀ q ∈ Tree.eqnsKids P ks, R q) →
    Tree.EveryKids (fun f σ => ∀ q ∈ evEqns σ ((Tree.node f σ [] []).events P), R q) ks
  | [], _ => by rw [Tree.EveryKids]; trivial
  | k :: ks, h => by
    rw [Tree.EveryKids]
    exact ⟨every_of_eqns k fun q hq => h q (by rw [Tree.eqnsKids]; exact List.mem_append_left _ hq),
      everyKids_of_eqns ks fun q hq => h q (by rw [Tree.eqnsKids]; exact List.mem_append_right _ hq)⟩
end

variable {f : FnId} {σ : Val} {ci : V → ℕ}

/-- **A typed atom's equations keep their addresses** under the re-chosen valuation. -/
theorem atomEqns_tokVal_fst {D : List V} {a : Atom} (ht : AtomTyped (tk f) D a) :
    (atomEqns (tokVal tk W f σ ci) a).map Prod.fst = (atomEqns σ a).map Prod.fst := by
  have hu : ∀ {a : Atom}, (∀ v ∈ atomUses a ++ atomTmps a, tk f v = false) →
      atomEqns (tokVal tk W f σ ci) a = atomEqns σ a := fun {a} h => by
    cases a with
    | load d p off =>
      simp only [atomEqns, tokVal_of_false (h p (by simp [atomUses])), tokVal_of_false (h d (by simp [atomUses]))]
    | rangeCheck x y t1 t2 k =>
      simp only [atomEqns, tokVal_of_false (h x (by simp [atomUses])), tokVal_of_false (h y (by simp [atomUses])),
        tokVal_of_false (h t1 (by simp [atomTmps])), tokVal_of_false (h t2 (by simp [atomTmps]))]
    | frameAddr p run =>
      simp only [atomEqns, tokVal_of_false (h p (by simp [atomUses]))]
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      simp only [List.getElem_mapIdx]
      rw [tokVal_of_false (h _ (by simp [atomUses]))]
    | touch t p =>
      simp only [atomEqns, tokVal_of_false (h p (by simp [atomUses])), tokVal_of_false (h t (by simp [atomTmps]))]
    | _ => rfl
  cases a with
  | load d p off => simp only [atomEqns, List.map_cons, List.map_nil, tokVal_of_false (show tk f p = false from ht)]
  | keccak => rfl
  | copy => rfl
  | _ => rw [hu ht]

/-- **The path equations' addresses are kept** under the re-chosen valuation of a typed program. -/
theorem evEqns_tokVal_fst (hTT : TokTyped P tk tr) {q : K × E}
    (hq : q ∈ evEqns (tokVal tk W f σ ci) ((Tree.node f (tokVal tk W f σ ci) [] []).events P)) :
    ∃ q' ∈ evEqns σ ((Tree.node f σ [] []).events P), q'.1 = q.1 := by
  rw [events_tokVal hTT (bufs := []) (kids := [])] at hq
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨D, ht⟩ := events_typed (P := P) (tk := tk) (tr := tr) (f := f) (σ := σ) (bufs := []) (kids := []) hTT e he
  cases e with
  | atom a =>
    have hm : q.1 ∈ (atomEqns σ a).map Prod.fst := by
      rw [← atomEqns_tokVal_fst (W := W) (ci := ci) ht]; exact List.mem_map_of_mem hq
    obtain ⟨q', hq', hf⟩ := List.mem_map.mp hm
    exact ⟨q', List.mem_flatMap.mpr ⟨_, he, hq'⟩, hf⟩
  | inK _ => exact (List.not_mem_nil hq).elim
  | call _ _ _ => exact (List.not_mem_nil hq).elim
  | skip _ _ => exact (List.not_mem_nil hq).elim

/-- **The re-tokened tree's equations name the tree's addresses.** -/
theorem eqns_retok_addr (hTT : TokTyped P tk tr) {t : Tree} {S : K → Prop} (h : ∀ q ∈ t.eqns P, S q.1) :
    ∀ q ∈ (t.retok P tk W).eqns P, S q.1 :=
  eqns_of_every (R := fun q => S q.1) _ (every_retok (fun f σ ci hQ q hq => by
    obtain ⟨q', hq', he⟩ := evEqns_tokVal_fst (ci := ci) (W := W) hTT hq
    exact he ▸ hQ q' hq') (every_of_eqns t h))

end Eqns

/-! ## Equations read back -/

section Read

variable {rd : Reader} {σ : Val}

/-- **An atom's equations hold** wherever its reader reads. -/
theorem atomEqns_readR : ∀ (a : Atom), a.Holds rd σ → ∀ q ∈ atomEqns σ a, (rd.read q.1).isSome = true →
    rd.read q.1 = some q.2
  | .load .., h, q, hq, _ => by rw [List.mem_singleton.mp hq]; exact h.2
  | .rangeCheck .., h, q, hq, _ => by
      simp only [atomEqns, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h.1.2
      · exact h.2.2.2
  | .touch .., h, q, hq, _ => by rw [List.mem_singleton.mp hq]; exact h.2
  | .frameAddr p run, h, q, hq, hs => by
      obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hq
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
      dsimp only at hw ⊢
      rw [hw, h.2 k hk w hw]
  | .const .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .add .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .mul .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .copy .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .assertEq .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .assertNe .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .assertInK .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .keccak .., _, _, hq, _ => (List.not_mem_nil hq).elim
  | .hint _, _, _, hq, _ => (List.not_mem_nil hq).elim

theorem evEqns_readR {es : List Ev} (h : ∀ e ∈ es, e.Holds rd σ) :
    ∀ q ∈ evEqns σ es, (rd.read q.1).isSome = true → rd.read q.1 = some q.2 := by
  intro q hq hi
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  cases e with
  | atom a => exact atomEqns_readR a (h _ he) q hq hi
  | inK _ => exact (List.not_mem_nil hq).elim
  | call _ _ _ => exact (List.not_mem_nil hq).elim
  | skip _ _ => exact (List.not_mem_nil hq).elim

mutual
/-- **The equations of a valid tree hold** wherever its reader reads. -/
theorem Tree.Valid.eqns_readR : ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets → ∀ q ∈ t.eqns P,
    (rd.read q.1).isSome = true → rd.read q.1 = some q.2
  | .node _ σ _ kids, _, _, ⟨fn, hf, _, es, vs, hw, _, hes, hk⟩, q, hq, hi => by
      rw [eqns_node hf hw] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact evEqns_readR hes q hq hi
      · exact Tree.KidsValid.eqns_readR σ kids (calls es) hk q hq hi
  | .phantom .., _, _, h, _, _, _ => h.elim

/-- `Tree.Valid.eqns_readR` for the callees. -/
theorem Tree.KidsValid.eqns_readR : ∀ (σ : Val) (ks : List Tree) (cs : List Call), Tree.KidsValid P rd σ cs ks →
    ∀ q ∈ Tree.eqnsKids P ks, (rd.read q.1).isSome = true → rd.read q.1 = some q.2
  | _, [], [], _, _, hq, _ => (List.not_mem_nil hq).elim
  | σ, k :: ks, c :: cs, ⟨_, hc, hks⟩, q, hq, hi => by
      rw [Tree.eqnsKids] at hq
      rcases List.mem_append.mp hq with hq | hq
      · by_cases ht : c.taken = true
        · rw [ite_eq_left ht] at hc
          exact Tree.Valid.eqns_readR k hc q hq hi
        · rw [ite_eq_right ht] at hc
          obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
          simp [Tree.eqns] at hq
      · exact Tree.KidsValid.eqns_readR σ ks cs hks q hq hi
  | _, [], _ :: _, h, _, _, _ => h.elim
  | _, _ :: _, [], h, _, _, _ => h.elim
end

/-- **A valid tree is valid on a reader agreeing where its equations name**, the reader reading there,
with the same `KECCAK` table. -/
theorem Tree.Valid.of_agree {rd' : Reader} (hT : rd'.rows = rd.rows ∧ rd'.out = rd.out ∧ rd'.free = rd.free)
    {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets)
    (ha : ∀ q ∈ t.eqns P, rd'.read q.1 = rd.read q.1 ∧ (rd.read q.1).isSome = true) : t.Valid P rd' args rets :=
  Tree.Valid.transfer hT t hv fun q hq => by
    rw [show rd' q.1 = rd'.read q.1 from rfl, (ha q hq).1]
    exact Tree.Valid.eqns_readR t hv q hq (ha q hq).2

end Read

end

end LeanVM.Guest.Memory
