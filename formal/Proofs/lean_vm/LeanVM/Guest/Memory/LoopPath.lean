/-
  LeanVM.Guest.Memory.LoopPath

  A loop helper's path: its body without the tail, the tail's guard, then its tail call.
-/

module

public import LeanVM.Core.Memory.StaticSound
public import LeanVM.Guest.Memory.StaticRun
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# A loop helper's path

`loop_path`: on a returning path of a loop helper of its shape (`loopShape`), the events are those of its body
without the tail (`loopBody`), the tail's guard `c`, then its tail call, entered unless `c` is zero; the next counter
is the counter times `g`, and `c` the next counter plus the end (`endVal`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- A loop helper's end at valuation `σ`: its second parameter, or the constant `g^e`. -/
def endVal (σ : Val) (fn : Fn) : Option ℕ → E
  | some e => ofK (addressOfIndex e)
  | none => match fn.params with
    | _ :: p1 :: _ => σ p1
    | _ => 0

/-- **A loop helper's path at its tail** `callIf c fn.id (i' :: prest)`: its events those of its body without the
tail, the tail's guard, then its tail call, entered unless the next counter meets the end. -/
theorem loop_tail {rd : Reader} {σ : Val} {fn : Fn} {e : Option ℕ} (hs : loopShape fn e = some (loopBody fn))
    {p0 c i' : V} {prest : List V} (hps : fn.params = p0 :: prest)
    (hb : fn.body = loopBody fn ++ [Stmt.callIf c fn.id (i' :: prest), Stmt.ret []]) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : HoldsAll rd σ es) :
    vs = [] ∧ ∃ es1, walk σ (loopBody fn) = .fall es1 ∧
      es = es1 ++ [.inK c, if σ c = 0 then .skip fn.id (i' :: prest) else .call fn.id (i' :: prest) []] ∧
      σ i' = σ p0 * ofK (addressOfIndex 1) ∧ σ c = σ p0 * ofK (addressOfIndex 1) + endVal σ fn e := by
  obtain ⟨c', i'', p0', prest', hps', hb', hnr, hst, x, y, hd, hxy⟩ := loopShape_spec hs
  rw [hps] at hps'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
  have ht := List.append_cancel_left (hb.symm.trans hb')
  simp only [List.cons.injEq, Stmt.callIf.injEq, and_true, true_and] at ht
  obtain ⟨rfl, rfl⟩ := ht
  rw [hb, walk_append] at hw
  rcases walk_noRet (σ := σ) (loopBody fn) hnr with ⟨es1, h1⟩ | h1
  · rw [h1] at hw
    simp only [walk, walk1, Out.seq, Out.pre, List.append_nil] at hw
    have hes : es = es1 ++ [.inK c, if σ c = 0 then .skip fn.id (i' :: prest) else .call fn.id (i' :: prest) []] := by
      cases hw; simp
    have hvs : vs = [] := by cases hw; rfl
    have hh1 : HoldsAll rd σ es1 := fun ev hev ↦ hh ev (by rw [hes]; exact List.mem_append_left _ hev)
    have hi := isStep_val hnr h1 hh1 hst
    have hc : σ c = σ x + σ y := defAtom_holds hnr h1 hh1 hd
    have hend : ∀ z, isEnd (loopBody fn) prest.head? e z = true → σ z = endVal σ fn e := fun z hz ↦ by
      obtain ⟨hn, hs'⟩ := isEnd_val hnr h1 hh1 hz
      cases e with
      | none =>
        have := hn rfl
        simp only [endVal, hps]
        cases prest with
        | nil => cases this
        | cons p1 _ => simp only [List.head?_cons, Option.some.injEq] at this; rw [this]
      | some e => exact hs' e rfl
    refine ⟨hvs, es1, h1, hes, hi, ?_⟩
    rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hc, isStep_val hnr h1 hh1 hx, hend y hy]
    · rw [hc, isStep_val hnr h1 hh1 hy, hend x hx, add_comm]
  · rw [h1] at hw; simp [Out.seq] at hw

/-- **A loop helper's path**: its events those of its body without the tail, the tail's guard,
then its tail call, entered unless the next counter meets the end. -/
theorem loop_path {rd : Reader} {σ : Val} {fn : Fn} {e : Option ℕ} (hs : loopShape fn e = some (loopBody fn))
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hh : HoldsAll rd σ es) :
    ∃ p0 prest c i' es1, fn.params = p0 :: prest ∧ walk σ (loopBody fn) = .fall es1 ∧
      es = es1 ++ [.inK c, if σ c = 0 then .skip fn.id (i' :: prest) else .call fn.id (i' :: prest) []] ∧
      σ i' = σ p0 * ofK (addressOfIndex 1) ∧ σ c = σ p0 * ofK (addressOfIndex 1) + endVal σ fn e := by
  obtain ⟨c, i', p0, prest, hps, hb, -⟩ := loopShape_spec hs
  obtain ⟨-, es1, h1, hes, hi, hc⟩ := loop_tail hs hps hb hw hh
  exact ⟨p0, prest, c, i', es1, hps, h1, hes, hi, hc⟩

theorem char2_eq {a b : E} (h : a + b = 0) : a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h; exact h

end

end LeanVM.Guest.Res
