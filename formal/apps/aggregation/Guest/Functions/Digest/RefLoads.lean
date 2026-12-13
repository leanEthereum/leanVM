/-
  Guest.Functions.Digest.RefLoads

  A linked function's loads read off its map, and a body of atoms then a return.
-/

module

public import Guest.Ref.Link
public import Guest.Memory.Straight

/-!
# Loads through a map

* `mapLoadsOk m l exp`: the loads `l`, in order, are at the terms and offsets `exp` under the map `m`
  (`mapLoadsOk_mem`: each load's base is its term's word at `m.sig ρ`);
* `holdsList_atomsRet`: a body of atoms then a return holds: its atoms hold, its return words satisfy `kret`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref
open Common.Parameters

@[expose] public section

/-- **The loads `l`, in order, at the terms and offsets `exp`** under the map `m`. -/
def mapLoadsOk {X : Type} [DecidableEq X] (m : Map X) (l : List (V × ℕ)) (exp : List (Tm X × ℕ)) : Bool :=
  decide (l.length = exp.length) && (l.zip exp).all fun p => Tm.eqb (m.h p.1.1) p.2.1 && decide (p.1.2 = p.2.2)

/-- **A load's base is its term's word**, its offset the term's. -/
theorem mapLoadsOk_mem {X : Type} [DecidableEq X] {m : Map X} {l : List (V × ℕ)} {exp : List (Tm X × ℕ)}
    (h : mapLoadsOk m l exp = true) (ρ : X → E) :
    ∀ q ∈ l, ∃ e ∈ exp, m.sig ρ q.1 = e.1.eval ρ ∧ q.2 = e.2 := by
  intro q hq
  simp only [mapLoadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hi' : i < exp.length := hl ▸ hi
  have hz := ha _ (List.getElem_mem (l := l.zip exp) (n := i) (by simp [hi, hi']))
  simp only [List.getElem_zip] at hz
  refine ⟨exp[i], List.getElem_mem hi', ?_, hz.2⟩
  show (m.h _).eval ρ = _
  rw [Tm.eqb_sound hz.1]

/-- **A body of atoms then a return holds**: its atoms hold and its return words satisfy `kret`. -/
theorem holdsList_atomsRet {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} :
    ∀ (as : List Atom) (vs : List V), Stmt.HoldsList C rd σ (as.map Stmt.atom ++ [.ret vs]) False kret →
      (∀ a ∈ as, a.Holds rd σ) ∧ kret (vs.map σ)
  | [], vs, h => by simpa [Stmt.HoldsList, Stmt.Holds] using h
  | a :: as, vs, h => by
    simp only [List.map_cons, List.cons_append, Stmt.HoldsList, Stmt.Holds] at h
    obtain ⟨ha, hr⟩ := holdsList_atomsRet as vs h.2
    exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ h.1) (ha b), hr⟩

end
end LeanVM.Guest.Functions.Digest
