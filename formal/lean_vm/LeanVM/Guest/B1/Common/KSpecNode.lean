/-
  LeanVM.Guest.B1.Common.KSpecNode

  A node's spec decoration from its own clauses and its callees'.
-/

module

public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.B1.Common.KSpecHeap

/-!
# A node's decoration

`Tree.KSpec.of_node`: a node is decorated from its `KNode`, its own clauses (parameters, returns, copies, loads)
and, for each callee entered, a decoration at its caller's states of the call's values.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {rdm : Reader}

/-- **The callees decorated**, each entered one at its caller's states of the call's values. -/
theorem Tree.KSpecKids.of_each {σ : Val} {sp : V → KeccakState} :
    ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rdm σ cs ks →
      (∀ c k, (c, k) ∈ cs.zip ks → c.taken = true → ∃ d, k.KSpec P tk H d (spAt sp c.args) (spAt sp c.rets)) →
      ∃ ds, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], _, _ => ⟨[], by rw [Tree.KSpecKids]; trivial⟩
  | c :: cs, k :: ks, ⟨_, _, hv⟩, hK => by
    obtain ⟨ds, hds⟩ := Tree.KSpecKids.of_each cs ks hv fun c' k' h => hK c' k' (List.mem_cons_of_mem _ h)
    by_cases ht : c.taken = true
    · obtain ⟨d, hd⟩ := hK c k List.mem_cons_self ht
      exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd, hds⟩⟩
    · exact ⟨KDec.none :: ds, by rw [Tree.KSpecKids]; exact ⟨fun h => absurd h ht, hds⟩⟩
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim

/-- **A node decorated** by `sp`: its `KNode`, its token parameters of states `ins`, its returned tokens of states
`outs`, its copies and loads of tokens as `Tree.KSpec` asks, and each callee entered decorated at its caller's
states. -/
theorem Tree.KSpec.of_node {f : FnId} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Tree.node f σ bufs ks).Valid P rdm args rets) {sp : V → KeccakState} (hn : KNode P tk f σ sp [])
    {ins outs : ℕ → KeccakState}
    (hl : ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      (∀ i p, fn.params[i]? = some p → tk f p = true → sp p = ins i) ∧
      (∀ i p, vs[i]? = some p → tk f p = true → sp p = outs i) ∧
      (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
      (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = true →
        sp x = H ((σ p).limb 0 * addressOfIndex off)) ∧
      ∀ c k, (c, k) ∈ (calls es).zip ks → c.taken = true →
        ∃ d, k.KSpec P tk H d (spAt sp c.args) (spAt sp c.rets)) :
    ∃ d, (Tree.node f σ bufs ks).KSpec P tk H d ins outs := by
  obtain ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩ := hv
  obtain ⟨hp, hr, hc, hld, hk⟩ := hl fn es vs hf hw
  obtain ⟨ds, hds⟩ := Tree.KSpecKids.of_each (calls es) ks hkv hk
  exact ⟨.node sp [] ds, by rw [Tree.KSpec]; exact ⟨hn, fn, es, vs, hf, hw, hp, hr, hc, hld, hds⟩⟩

/-- **A node decorated by `sp` at every pair of states `IO` allows**: `Tree.KSpec.of_node` with its parameters' and
returns' clauses under `IO`, one decoration for all of them. -/
theorem Tree.KSpec.of_nodeP {f : FnId} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Tree.node f σ bufs ks).Valid P rdm args rets) {sp : V → KeccakState} (hn : KNode P tk f σ sp [])
    (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop)
    (hl : ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
      (∀ ins outs, IO ins outs → (∀ i p, fn.params[i]? = some p → tk f p = true → sp p = ins i) ∧
        (∀ i p, vs[i]? = some p → tk f p = true → sp p = outs i)) ∧
      (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
      (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = true →
        sp x = H ((σ p).limb 0 * addressOfIndex off)) ∧
      ∀ c k, (c, k) ∈ (calls es).zip ks → c.taken = true →
        ∃ d, k.KSpec P tk H d (spAt sp c.args) (spAt sp c.rets)) :
    ∃ d, ∀ ins outs, IO ins outs → (Tree.node f σ bufs ks).KSpec P tk H d ins outs := by
  obtain ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩ := hv
  obtain ⟨hio, hc, hld, hk⟩ := hl fn es vs hf hw
  obtain ⟨ds, hds⟩ := Tree.KSpecKids.of_each (calls es) ks hkv hk
  exact ⟨.node sp [] ds, fun ins outs h => by
    rw [Tree.KSpec]; exact ⟨hn, fn, es, vs, hf, hw, (hio ins outs h).1, (hio ins outs h).2, hc, hld, hds⟩⟩

/-- An entered callee of a valid node is valid at its call's words, of its call's function. -/
theorem kidsValid_zip {σ : Val} : ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rdm σ cs ks →
    ∀ {c : Call} {k : Tree}, (c, k) ∈ cs.zip ks → c.taken = true →
      k.name = c.f ∧ k.Valid P rdm (c.args.map σ) (c.rets.map σ)
  | [], [], _, _, _, h, _ => by simp at h
  | c :: cs, k :: ks, ⟨hn, hkv, hv⟩, c', k', h, ht => by
    rcases List.mem_cons.mp h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [ht, ↓reduceIte] at hkv
      exact ⟨hn, hkv⟩
    · exact kidsValid_zip hv h ht
  | [], _ :: _, hv, _, _, _, _ => hv.elim
  | _ :: _, [], hv, _, _, _, _ => hv.elim

end

end LeanVM.Guest.Memory
