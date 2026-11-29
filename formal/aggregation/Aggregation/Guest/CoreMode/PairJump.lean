/-
  Aggregation.Guest.CoreMode.PairJump

  The pairing's jumps: what a `JUMP` the pass accepted is, by its condition and target cells or by
  the head statement past its reads, and the path's events from the position it jumps from to the
  position of the side the run takes.
-/

module

public import Aggregation.Guest.CoreMode.PairHeap
public import Aggregation.Guest.Bridge.AlignJump
public import Aggregation.Guest.Bridge.StepRule

/-!
# The pairing's jumps

`Bridge/AlignJump.lean`'s lemmas for the pairing's pass (`jumpStepH`, `headStepH`), for any body:

* what a jump passed (`jumpH_zero`, `jumpH_fwd`, `headH_ite`, `headH_ret`, `headH_call`, `headH_callIf`,
  `headH_dispatch`, `headH_match_nz`; `jumpH_match` is `PairSound`'s), and that the head statement past the
  reads is one of these (`headH_stmt`), which `PairSpec.lean` states by positions (`JumpAt`);
* the side the run takes, by positions (`side_ite`, `side_arm`): the path's events from a branch are its
  condition, then the side its valuation picks; from a `match`, the arm its selector picks.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

public section

variable {P : PairCtx} {i oc od of : ℕ} {tabs : List (ℕ × Zip × ℕ)} {z zs : Zip}
  {r : Option Zip × List (ℕ × Zip)}

/-! ## What a jump passed -/

/-- A jump on a constant `0`: never taken, the zipper falling through. -/
theorem jumpH_zero (h : jumpStepH P i oc od of tabs z zs = some r) (hz : P.X.zeroAt oc = true) : r = (some z, []) := by
  simp only [jumpStepH, hz, Bool.cond_true, Option.some.injEq] at h
  exact h.symm

/-- A forward jump in the frame to a constant pc: the zipper at the target. -/
theorem jumpH_fwd (h : jumpStepH P i oc od of tabs z zs = some r) (hzero : P.X.zeroAt oc = false)
    (hfwd : fwdJ P.X i oc od of = true) :
    P.X.nzAt oc = true ∧ P.X.selfAt of = true ∧ ∃ t o, P.X.pcAt od = some t ∧ P.X.fwdOff i t = some o ∧
      r = (none, [(o, z)]) := by
  have hf := hfwd
  simp only [fwdJ, Bool.and_eq_true] at hf
  simp only [jumpStepH, hzero, hfwd, Bool.cond_false, Bool.cond_true] at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hf.1.1, hf.1.2, t, o, ht, ho, rfl⟩

theorem headH_of (h : jumpStepH P i oc od of tabs z zs = some r) (hzero : P.X.zeroAt oc = false)
    (hfwd : fwdJ P.X i oc od of = false) : headStepH P i oc od of tabs zs = some r := by
  simpa only [jumpStepH, hzero, hfwd, Bool.cond_false] using h

/-- **The head statement** a jump steps by: none of an atom. -/
theorem headH_stmt (h : headStepH P i oc od of tabs zs = some r) :
    ∃ s ss, zs.cur = s :: ss ∧ ∀ a, s ≠ .atom a := by
  rcases hc : zs.cur with _ | ⟨s, ss⟩
  · simp [headStepH, hc] at h
  · refine ⟨s, ss, rfl, fun a ha ↦ ?_⟩
    subst ha
    simp [headStepH, hc] at h

/-- A branch: on its condition's cell, the zero side falling through, the other at the target. -/
theorem headH_ite {c : V} {zb nb ss : List Stmt} (h : headStepH P i oc od of tabs zs = some r)
    (hz : zs.cur = .ite c zb nb :: ss) :
    P.X.locAt c.idx = oc ∧ P.X.selfAt of = true ∧ ∃ t cz cn o, P.X.pcAt od = some t ∧
      P.nL (zs.enter (.ite c zb nb) ss 0) = some cz ∧ P.nL (zs.enter (.ite c zb nb) ss 1) = some cn ∧
      P.X.fwdOff i t = some o ∧ r = (some cz, [(o, cn)]) := by
  simp only [headStepH, hz] at h
  cases hb : (Nat.beq (P.X.locAt c.idx) oc && P.X.selfAt of) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · cases h
  simp only [Bool.and_eq_true, Nat.beq_eq] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  split at h
  · rename_i t cz cn ht hcz hcn
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, cz, cn, o, ht, hcz, hcn, ho, rfl⟩
  · cases h

/-- A return: `main`'s the halting jump, any other's `od = 0`, `of = 1`; nothing falls through. -/
theorem headH_ret {vs : List V} {ss : List Stmt} (h : headStepH P i oc od of tabs zs = some r)
    (hz : zs.cur = .ret vs :: ss) :
    r = (none, []) ∧ P.X.nzAt oc = true ∧
      (if P.X.main then P.X.selfAt of = true ∧ P.X.pcAt od = some P.X.halt else od = 0 ∧ of = 1) := by
  simp only [headStepH, hz] at h
  cases hm : P.X.main <;> simp only [hm, Bool.cond_true, Bool.cond_false] at h
  · cases hb : (P.X.nzAt oc && Nat.beq od 0 && Nat.beq of 1) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h
    cases h
    simp only [Bool.and_eq_true, Nat.beq_eq] at hb
    exact ⟨rfl, hb.1.1, by simpa using ⟨hb.1.2, hb.2⟩⟩
  · cases hb : (P.X.nzAt oc && P.X.selfAt of && P.X.pcAt od == some P.X.halt) <;>
      simp only [hb, Bool.cond_true, Bool.cond_false] at h
    · cases h
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨rfl, hb.1.1, by simpa using ⟨hb.1.2, hb.2⟩⟩

/-- A call site: the callee's entry the destination, the rest at the site's return pc. -/
theorem headH_call {f : FnId} {args rets : List V} {ss : List Stmt} (h : headStepH P i oc od of tabs zs = some r)
    (hz : zs.cur = .call f args rets :: ss) :
    P.X.nzAt oc = true ∧ ∃ s t c o, P.X.siteAt of args rets = some s ∧ P.X.pcAt od = some t ∧ P.X.entOk t f = true ∧
      P.nL (zs.next ss) = some c ∧ P.X.fwdOff i s.r = some o ∧ r = (none, [(o, c)]) := by
  simp only [headStepH, hz] at h
  split at h
  · rename_i s t c hs ht hc
    cases he : (P.X.nzAt oc && P.X.entOk t f) <;> simp only [he, Bool.cond_true, Bool.cond_false] at h
    · cases h
    simp only [Bool.and_eq_true] at he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨he.1, s, t, c, o, hs, ht, he.2, hc, ho, rfl⟩
  · cases h

/-- A conditional call: on its condition's cell, the callee's entry the destination, the rest falling
through, at a site returning to the next offset or a loop's tail call before the closing `ret []`. -/
theorem headH_callIf {c : V} {f : FnId} {args : List V} {ss : List Stmt} (h : headStepH P i oc od of tabs zs = some r)
    (hz : zs.cur = .callIf c f args :: ss) :
    P.X.locAt c.idx = oc ∧ ∃ t ca, P.X.pcAt od = some t ∧ P.X.entOk t f = true ∧ P.nL (zs.next ss) = some ca ∧
      r = (some ca, []) ∧ ((P.X.nextAt of = true ∧ retNil ca.pos = true) ∨
        (P.X.nextAt of = false ∧ ∃ s, P.X.siteAt of args [] = some s ∧ s.r = P.X.entry + i + 1)) := by
  simp only [headStepH, hz] at h
  cases hb : Nat.beq (P.X.locAt c.idx) oc <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · cases h
  refine ⟨Nat.beq_eq.mp hb, ?_⟩
  split at h
  · rename_i t ca ht hca
    cases he : P.X.entOk t f <;> simp only [he, Bool.cond_true, Bool.cond_false] at h
    · cases h
    cases hn : P.X.nextAt of <;> simp only [hn, Bool.cond_true, Bool.cond_false] at h
    · split at h
      · rename_i s hs
        cases hsr : Nat.beq s.r (P.X.entry + i + 1) <;> simp only [hsr, Bool.cond_true, Bool.cond_false] at h
        · cases h
        cases h
        exact ⟨t, ca, ht, he, hca, rfl, Or.inr ⟨rfl, s, hs, Nat.beq_eq.mp hsr⟩⟩
      · cases h
    · cases hrn : retNil ca.pos <;> simp only [hrn, Bool.cond_true, Bool.cond_false] at h
      · cases h
      cases h
      exact ⟨t, ca, ht, he, hca, rfl, Or.inl ⟨rfl, hrn⟩⟩
  · cases h

/-- A dispatch: on a nonzero constant, its site's target cell the destination, the rest at the site's
return pc. -/
theorem headH_dispatch {x : V} {fs : List FnId} {args rets : List V} {ss : List Stmt}
    (h : headStepH P i oc od of tabs zs = some r) (hz : zs.cur = .dispatch x fs args rets :: ss) :
    P.X.nzAt oc = true ∧ od ≠ 0 ∧ ∃ s c o, P.X.siteAt of args rets = some s ∧ s.tgt = od ∧
      P.nL (zs.next ss) = some c ∧ P.X.fwdOff i s.r = some o ∧ r = (none, [(o, c)]) := by
  simp only [headStepH, hz] at h
  split at h
  · rename_i s c hs hc
    cases he : (P.X.nzAt oc && Nat.beq s.tgt od && !Nat.beq od 0) <;>
      simp only [he, Bool.cond_true, Bool.cond_false] at h
    · cases h
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at he
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨he.1.1, fun h0 ↦ by simp [h0] at he, s, c, o, hs, he.1.2, hc, ho, rfl⟩
  · cases h

/-- A `match`'s table jump: on a nonzero constant, through its own frame pointer, at a table. -/
theorem headH_match_nz {P : PairCtx} {i oc od of : ℕ} {tabs : List (ℕ × Zip × ℕ)} {zs : Zip}
    {r : Option Zip × List (ℕ × Zip)} {x : V} {arms : List (List Stmt)} {ss : List Stmt}
    (h : headStepH P i oc od of tabs zs = some r) (hz : zs.cur = .match_ x arms :: ss) :
    P.X.nzAt oc = true ∧ P.X.selfAt of = true ∧ ∃ a, getF P.X.arms od = some a := by
  simp only [headStepH, hz] at h
  cases hs : (P.X.nzAt oc && P.X.selfAt of) <;> simp only [hs, Bool.cond_true, Bool.cond_false] at h
  · cases h
  simp only [Bool.and_eq_true] at hs
  refine ⟨hs.1, hs.2, ?_⟩
  cases ha : getF P.X.arms od
  · rw [ha] at h; cases h
  · exact ⟨_, rfl⟩

/-! ## The events on the way, by positions -/

variable {σ : Val}

/-- **A branch's side, by positions**: the path from an `ite` is its condition, then the side its
valuation picks. -/
theorem side_ite {c : V} {zb nb rest : List Stmt} {es : List Ev} {vs : List V}
    (hp : walk σ (.ite c zb nb :: rest) = .ret es vs) :
    ∃ es', es = .inK c :: es' ∧ walk σ ((if σ c = 0 then zb else nb) ++ rest) = .ret es' vs := by
  rw [walk_ite_cons] at hp
  obtain ⟨es', hes', rfl⟩ := pre_eq_ret hp
  exact ⟨es', rfl, hes'⟩

/-- **A `match`'s arm, by positions**: the path from a `match` is the arm its selector picks, the
selector `g^k`. -/
theorem side_arm {x : V} {arms : List (List Stmt)} {rest : List Stmt} {es : List Ev} {vs : List V}
    (hp : walk σ (.match_ x arms :: rest) = .ret es vs) :
    ∃ k, ∃ hk : k < arms.length, σ x = ofK (g ^ k) ∧ walk σ (arms[k] ++ rest) = .ret es vs := by
  rw [walk_match_cons] at hp
  obtain ⟨k, hk, hxk, hwa⟩ := walkArms_take arms 0 (seq_ne_stuck hp)
  refine ⟨k, hk, by simpa [addressOfIndex] using hxk, ?_⟩
  rw [walk_append]
  rw [hwa] at hp
  exact hp

end

end LeanVM.Guest.CoreMode
