/-
  LeanVM.Guest.B1.Common.LoopEvery

  A loop helper's counter at every node of a valid tree of it.
-/

module

public import LeanVM.Guest.Memory.LoopPath
public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.Exact.Every
import LeanVM.Guest.Value.Bits
import Mathlib.Algebra.CharP.Two

/-!
# A loop's counter, node by node

A loop helper of its shape (`loopShape fn none`) whose block calls nothing, entered at `g^q`, `q < m`, with end `g^m`
and further parameters `ps`: each of its iterations runs at a counter `g^q'`, `q' < m`, with the same end and further
parameters (`loop_every`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Res
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- An iteration of `f` at a counter below `g^m`, its end `g^m`, its further parameters `ps`. -/
def LoopAt (f : FnId) (p0 p1 : V) (prest : List V) (m : ℕ) (ps : List E) (g : FnId) (σ : Val) : Prop :=
  g = f ∧ ∃ q < m, σ p0 = gen ^ q ∧ σ p1 = gen ^ m ∧ prest.map σ = ps

variable {P : Core.Program} {rd : Reader}

theorem loop_calls' {σ : Val} {f : FnId} {c i' : V} {prest : List V} {es1 : List Ev} :
    calls (es1 ++ [.inK c, if σ c = 0 then .skip f (i' :: prest) else .call f (i' :: prest) []]) =
      calls es1 ++ [⟨f, i' :: prest, [], decide (σ c ≠ 0)⟩] := by
  simp only [calls, List.filterMap_append]
  congr 1
  split_ifs with h <;> simp [List.filterMap_cons, Ev.call?, h]

/-- A loop helper's shape from its check. -/
theorem loopShape_body {fn : Fn} {e : Option ℕ} (h : (loopShape fn e).isSome = true) :
    loopShape fn e = some (loopBody fn) := by
  obtain ⟨pre, hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, _, _, _, hb, -⟩ := loopShape_spec hp
  rw [hp, loopBody, hb]
  simp

/-- **A loop's iterations at counters below its end.** -/
theorem loop_every {f : FnId} {fn : Fn} (hf : P.find? f = some fn) (hs : loopShape fn none = some (loopBody fn))
    (hnc : Stmt.blockCallees (loopBody fn) = []) {p0 p1 : V} {prest : List V}
    (hps : fn.params = p0 :: p1 :: prest) {m : ℕ} {ps : List E} :
    ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets → t.name = f → ∀ q < m,
      args = gen ^ q :: gen ^ m :: ps → t.Every (LoopAt f p0 p1 prest m ps)
  | .node g σ bufs kids, args, rets, hv, hn, q, hq, ha => by
    simp only [Tree.name] at hn
    subst hn
    have hv' := hv
    obtain ⟨fn', hf', hpm, es, vs, hw, -, hh, hk⟩ := hv'
    rw [hf] at hf'
    cases hf'
    rw [hps, ha] at hpm
    simp only [List.map_cons, List.cons.injEq] at hpm
    obtain ⟨h0, h1, h2⟩ := hpm
    obtain ⟨p0', prest', c, i', es1, hps', h1w, hes, hi, hc⟩ := loop_path hs hw hh
    rw [hps] at hps'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
    have hc1 : calls es1 = [] := by
      rcases hce : calls es1 with _ | ⟨c1, _⟩
      · rfl
      · have hm : c1 ∈ calls (walk σ (loopBody fn)).evs := by rw [h1w, Out.evs, hce]; exact List.mem_cons_self
        have := walk_callees (σ := σ) _ hm
        rw [hnc] at this
        cases this
    rw [hes, loop_calls', hc1, List.nil_append, Program.id_of_find? hf] at hk
    have hend : endVal σ fn none = gen ^ m := by simp only [endVal, hps, h1]
    have hg1 : ofK (addressOfIndex 1) = gen := by rw [← Value.gen_pow_eq_ofK, pow_one]
    rw [hg1, h0, ← pow_succ] at hi
    rw [hg1, h0, ← pow_succ, hend] at hc
    rw [Tree.every_node]
    refine ⟨⟨rfl, q, hq, h0, h1, h2⟩, ?_⟩
    match kids, hk with
    | [k], ⟨hkn, hkv, _⟩ =>
      rw [Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases ht : σ c = 0
      · simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨_, _, rfl⟩, -⟩ := hkv
        exact Tree.every_phantom
      · simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hkv
        have hq1 : q + 1 < m := by
          rcases Nat.lt_or_ge (q + 1) m with h | h
          · exact h
          · exfalso
            apply ht
            rw [hc, show m = q + 1 by omega, CharTwo.add_self_eq_zero]
        refine loop_every hf hs hnc hps k hkv hkn (q + 1) hq1 ?_
        simp only [List.map_cons, hi, h1, h2]
  | .phantom .., _, _, hv, _, _, _, _ => hv.elim
termination_by t => sizeOf t
decreasing_by simp_wf; omega

end

end LeanVM.Guest.B1
