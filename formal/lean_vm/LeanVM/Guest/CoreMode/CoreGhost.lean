/-
  LeanVM.Guest.CoreMode.CoreGhost

  Ghost words: a valuation's ghost values set (`setG`), and a function naming no ghost value
  (`ngB`), so that setting them changes none of its path's values.
-/

module

public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.CoreMode.HeapBase
public import LeanVM.Core.Memory.Retemp

/-!
# Ghost words on the core route

A heap signature's ghost slot `j` is the value `V.n (GB + j)` of the function's own pass, a value its
body never names (`ngB`). So the valuation of an honest instance can be given any ghost words `gw`
(`setG σ gw`): its path and its events are the same, and only its residuals (which may name ghosts) are
to be shown at the new valuation.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (stmtsOf)

@[expose] public section

/-- **A valuation with ghost words**: the values `V.n (GB + j)`, `j` below their count, hold `gw[j]`. -/
def setG (σ : Val) (gw : List E) : Val := fun v ↦
  if v.path = [] ∧ v.tag = 0 ∧ GB ≤ v.idx then (gw[v.idx - GB]?).getD (σ v) else σ v

theorem setG_eq {σ : Val} {gw : List E} {v : V} (h : v.idx < GB) : setG σ gw v = σ v := by
  unfold setG
  split_ifs with h'
  · omega
  · rfl

theorem ownG_setG {σ : Val} {gw : List E} {G : HSig} (h : gw.length = G.ghosts) : ownG G (setG σ gw) = gw := by
  refine List.ext_getElem (by simp [ownG, h]) fun j h1 h2 ↦ ?_
  simp only [ownG, List.getElem_map, List.getElem_range, vw, setG, V.n]
  simp [h2]

theorem setG_ghost0 (σ : Val) (w : E) : setG σ [w] (V.n GB) = w := by
  have h := ownG_setG (G := ({ ghosts := 1 } : HSig)) (σ := σ) (gw := [w]) rfl
  simpa [ownG, vw] using h

/-- A heap hint's pointer is a value it names. -/
theorem hintHeap_uses {h : Hint} {p : V} {off len : ℕ} (hh : hintHeap h = some (p, off, len)) : p ∈ hintUses h := by
  cases h <;> simp only [hintHeap] at hh <;> (try split at hh) <;> simp_all [hintUses, destUses]

/-- An event's check depends only on the values it names. -/
theorem holds_congr {rd : Reader} {σ σ' : Val} {e : Ev} (h : ∀ v ∈ e.uses ++ e.tmps, σ' v = σ v) :
    e.Holds rd σ' ↔ e.Holds rd σ := by
  cases e with
  | atom a => exact Memory.atom_holds_congr a h
  | inK c => simp only [Ev.Holds, h c (by simp [Ev.uses])]
  | call _ _ _ => exact Iff.rfl
  | skip _ _ => exact Iff.rfl

end

@[expose] public section

variable {κ : ℕ}

/-- **The function names no ghost value**: fewer than `GB` parameters, every value and temporary of its
body, and every value of each of its statements, below `GB`. -/
def ngB (fn : Fn) : Bool :=
  Nat.blt fn.params.length GB && (Stmt.usesList fn.body ++ Stmt.tmpsList fn.body).all (fun v ↦ Nat.blt v.idx GB) &&
    (stmtsOf fn.body).all fun s ↦ (Stmt.uses s).all fun v ↦ Nat.blt v.idx GB

theorem calls_uses {es : List Ev} {i : ℕ} {c : Call} (h : (calls es)[i]? = some c) :
    ∃ e ∈ es, ∀ v ∈ c.args ++ c.rets, v ∈ e.uses := by
  have hm : c ∈ calls es := List.mem_of_getElem? h
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hm
  refine ⟨e, he, fun v hv ↦ ?_⟩
  cases e with
  | call f a r =>
    simp only [Ev.call?, Option.some.injEq] at hc
    subst hc
    simpa [Ev.uses] using hv
  | skip f a =>
    simp only [Ev.call?, Option.some.injEq] at hc
    subst hc
    simpa [Ev.uses] using hv
  | atom _ => simp [Ev.call?] at hc
  | inK _ => simp [Ev.call?] at hc

theorem usesList_mem {v : V} : ∀ {l : List Stmt}, v ∈ Stmt.usesList l → ∃ t ∈ l, v ∈ Stmt.uses t
  | [], h => by simp [Stmt.usesList] at h
  | s :: l, h => by
    rw [Stmt.usesList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨t, ht, h⟩ := usesList_mem h
      exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

end

end LeanVM.Guest.CoreMode
