/-
  LeanVM.Guest.B1.Common.KNodeStraight

  A straight function's node decorated (`Tree.KSpec`), and the values its atoms name, which are no temporaries.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree
public import LeanVM.Guest.Memory.GuestFresh

/-!
# Straight functions

A straight function's body is atoms then a `ret`. A value one of its atoms names is no temporary
(`not_mem_temps_of_atom`, from the guest's freshness), so a re-choice of the token values and temporaries keeps
every data value its atoms name. Its node is decorated by `sp` (`kspec_straight`) when it is `KNode` and `sp` meets
the edge clauses: its token parameters and returned tokens have the caller's states, a copied token its source's,
and no load names a token.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- The values a straight body names: its atoms', then its returned values. -/
theorem usesList_atoms_ret (vs : List V) :
    ∀ as : List Atom, Stmt.usesList (as.map .atom ++ [.ret vs]) = as.flatMap atomUses ++ vs
  | [] => by simp [Stmt.usesList, Stmt.uses]
  | a :: as => by
    rw [List.map_cons, List.cons_append, Stmt.usesList, usesList_atoms_ret vs as, Stmt.uses, List.flatMap_cons,
      List.append_assoc]

/-- The temporaries of a straight body: its atoms'. -/
theorem tmpsList_atoms_ret (vs : List V) :
    ∀ as : List Atom, Stmt.tmpsList (as.map .atom ++ [.ret vs]) = as.flatMap atomTmps
  | [] => by simp [Stmt.tmpsList, Stmt.tmps]
  | a :: as => by
    rw [List.map_cons, List.cons_append, Stmt.tmpsList, tmpsList_atoms_ret vs as, Stmt.tmps, List.flatMap_cons]

/-- **A straight function without range checks or touches has no temporaries.** -/
theorem temps_straight {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {as : List Atom} {vs : List V}
    (hb : fn.body = as.map .atom ++ [.ret vs]) (h : ∀ a ∈ as, atomTmps a = []) : coreProgram.temps f = [] := by
  simp only [Program.temps, hf]
  rw [hb, tmpsList_atoms_ret]
  exact List.flatMap_eq_nil_iff.mpr h

/-- **A value the body names is no temporary.** -/
theorem not_mem_temps_of_uses {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {v : V}
    (hv : v ∈ Stmt.usesList fn.body) : v ∉ coreProgram.temps f := by
  rw [Program.temps, hf]
  exact fun ht => ((coreProgram_fresh fn (List.mem_of_find?_eq_some hf)).2 v ht).1 hv

/-- **A value an atom of a straight body names is no temporary.** -/
theorem not_mem_temps_of_atom {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {as : List Atom}
    {vs : List V} (hb : fn.body = as.map .atom ++ [.ret vs]) {a : Atom} (ha : a ∈ as) {v : V}
    (hv : v ∈ atomUses a) : v ∉ coreProgram.temps f :=
  not_mem_temps_of_uses hf (by
    rw [hb, usesList_atoms_ret]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hv⟩))

/-- A `KECCAK` atom's exactness reads only the values it names. -/
theorem keccakExact_congr {rd : Reader} {σ σ' : Val} :
    ∀ {a : Atom}, (∀ v ∈ atomUses a, σ' v = σ v) → (KeccakExact rd σ' a ↔ KeccakExact rd σ a)
  | .keccak msgs tok outs imm flags, h => by
    simp only [atomUses, List.mem_append, List.mem_cons] at h
    have e1 : msgs.map σ' = msgs.map σ := List.map_congr_left fun v hv => h v (Or.inl hv)
    have e2 : σ' tok = σ tok := h tok (Or.inr (Or.inl rfl))
    have e3 : outs.map σ' = outs.map σ := List.map_congr_left fun v hv => h v (Or.inr (Or.inr hv))
    simp only [KeccakExact, e1, e2, e3]
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .frameAddr .., _ | .hint _, _ | .touch .., _ => Iff.rfl

/-- **`KNode` of a function without token values**, outside `freeFns`: a re-choice changes only temporaries, which
no path and no `KECCAK` reads, so the node exact on every table is `KNode` on any decoration. -/
theorem KNode.of_noTok {tk : FnId → V → Bool} {f : FnId} {σ : Val} {sp : V → KeccakState} (hf : f ∉ freeFns)
    (htk : ∀ v, tk f v = false) (h : ∀ rd, KeccakExactAt coreProgram rd f σ) :
    KNode coreProgram tk f σ sp [] := by
  intro σ' hσ rdm rd fn es vs hfn hw _ _
  refine keccakExactAtF_of_not_free hf fun a ha => ?_
  have hu : ∀ v ∈ Stmt.usesList fn.body, σ' v = σ v := fun v hv => hσ v (htk v) (not_mem_temps_of_uses hfn hv)
  have hw' : walk σ fn.body = .ret es vs := by rw [← walk_congr fn.body hu]; exact hw
  rw [Memory.events_node hfn hw] at ha
  have hin := walk_within (σ := σ') fn.body
  rw [hw] at hin
  exact (keccakExact_congr fun v hv => hu v (hin.1 _ ha v hv)).mpr
    (h rd a (by rw [Memory.events_node hfn hw']; exact ha))

/-- A path of atoms makes no call. -/
theorem calls_atoms (as : List Atom) : calls (as.map Ev.atom) = [] := by
  simp [calls, List.filterMap_map, Ev.call?]

/-- **A straight node decorated**: `KNode`, its token parameters and returned tokens of the states `ins`, `outs`, a
copied token of its source's state, no load of a token. -/
theorem kspec_straight {tk : FnId → V → Bool} {H : K → KeccakState} {f : FnId} {fn : Fn} {σ : Val}
    {sp : V → KeccakState} {ins outs : ℕ → KeccakState} {as : List Atom} {vs : List V}
    (hk : KNode coreProgram tk f σ sp []) (hf : coreProgram.find? f = some fn)
    (hw : walk σ fn.body = .ret (as.map Ev.atom) vs)
    (hp : ∀ i p, fn.params[i]? = some p → tk f p = true → sp p = ins i)
    (hr : ∀ i p, vs[i]? = some p → tk f p = true → sp p = outs i)
    (hc : ∀ x y, Atom.copy x y ∈ as → tk f x = true → sp x = sp y)
    (hl : ∀ x p off, Atom.load x p off ∈ as → tk f x = false) :
    (Memory.Tree.node f σ [] []).KSpec coreProgram tk H (.node sp [] []) ins outs := by
  refine ⟨hk, fn, as.map Ev.atom, vs, hf, hw, hp, hr, fun x y hxy hx => hc x y ?_ hx,
    fun x p off hxp hx => ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hxy
    obtain rfl := Ev.atom.inj he
    exact ha
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hxp
    obtain rfl := Ev.atom.inj he
    rw [hl x p off ha] at hx
    exact absurd hx Bool.false_ne_true
  · rw [calls_atoms]
    exact trivial

end
end LeanVM.Guest.B1
