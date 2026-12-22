/-
  LeanVM.Compiler.Check.Complete.Frame.Slices

  The check of a long function in pieces.
-/

module

public import LeanVM.Compiler.Check.Complete.Check

/-!
# Checking a chain in pieces

The walk of a function as equations. A stage is cut into runs of arms, each run's summary (`Sm`) from the state before
the stage: `ckRun_append` glues them, `ckL_open` goes into a chain, and `checkC_of` gives the function's check from its
parts.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

variable {e : Env}

/-! ## Runs of arms -/

theorem Sm.join_assoc (a b c : Sm) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> simp [Sm.join, Nat.lor_assoc, Nat.land_assoc]

/-- **Two runs of arms of one stage**, each checked from the state `st` before the stage. The first has none of the
stage's last arm. -/
theorem ckRun_append {ex exl : Leave} {a2 : List (List Stmt)} {b2 : List (List PStmt)} {st : CSt} {m2 : Sm}
    (h2 : ckRun e ex exl a2 b2 st = some m2) (hne : isNil b2 = false) :
    ∀ {a1 : List (List Stmt)} {b1 : List (List PStmt)} {m1 : Sm}, ckRun e ex ex a1 b1 st = some m1 →
      ckRun e ex exl (a1 ++ a2) (b1 ++ b2) st = some (m1.join m2)
  | [], [], _, h1 => by cases h1; exact h2
  | [], _ :: _, _, h1 => by simp [ckRun] at h1
  | _ :: _, [], _, h1 => by simp [ckRun] at h1
  | a :: as, b :: bs, m1, h1 => by
    rw [ckRun] at h1
    split at h1
    · next r hr =>
      rw [Bool.cond_self] at h1
      split at h1
      · next m hm =>
        split at h1
        · next m3 h3 =>
          cases h1
          have hn : isNil (bs ++ b2) = false := by
            cases bs with
            | nil => exact hne
            | cons _ _ => rfl
          rw [List.cons_append, List.cons_append, ckRun, hr]
          simp only [hn, Bool.cond_false, hm, ckRun_append h2 hne h3, Sm.join_assoc]
        · cases h1
      · cases h1
    · cases h1

/-- A one-stage `match`'s arms (`ckArms`) are a run that leaves by the join: they can be cut too. -/
theorem ckArms_run {st : CSt} {jn one sfp : Nat} {ps : List PStmt} : ∀ {arms : List (List Stmt)}
    {blocks : List (List PStmt)} {m : Sm}, ckRun e (.join jn one sfp) .fall arms blocks st = some m →
    ckArms e arms blocks st jn one sfp ps = Sm.go st (fun st1 => some (.fall st1 ps)) (some m)
  | [], [], _, h => by cases h; simp [ckArms, Sm.go]
  | [], _ :: _, _, h => by simp [ckRun] at h
  | _ :: _, [], _, h => by simp [ckRun] at h
  | a :: as, b :: bs, m, h => by
    rw [ckRun] at h
    split at h
    · next r hr =>
      split at h
      · next m1 hm1 =>
        split at h
        · next m2 h2 =>
          cases h
          have ih := ckArms_run (ps := ps) h2
          have hd : r.armDone (isNil bs) jn one sfp = true ∧
              ((r = .ret ∧ m1 = .ret) ∨ ∃ st1 ps1, r = .fall st1 ps1 ∧ m1 = st1.sm) := by
            cases r with
            | ret => cases hm1; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            | fall st1 ps1 =>
              cases hn : isNil bs with
              | true =>
                rw [hn, Bool.cond_true] at hm1
                simp only [Leave.out] at hm1
                split at hm1
                · cases hm1; exact ⟨rfl, Or.inr ⟨_, _, rfl, rfl⟩⟩
                · cases hm1
              | false =>
                rw [hn, Bool.cond_false] at hm1
                simp only [Leave.out] at hm1
                split at hm1
                · rw [Bool.cond_eq_ite] at hm1
                  split at hm1
                  · next hb => cases hm1; exact ⟨by simpa [Res.armDone] using hb, Or.inr ⟨_, _, rfl, rfl⟩⟩
                  · cases hm1
                · cases hm1
          rw [ckArms, hr]
          simp only [hd.1, Bool.cond_true, ih]
          rcases hd.2 with ⟨rfl, rfl⟩ | ⟨st1, ps1, rfl, rfl⟩ <;> cases m2 <;> rfl
        · cases h
      · cases h
    · cases h

/-! ## The block around a chain -/

variable {s : Stmt} {ss : List Stmt} {st st0 st1 : CSt} {ps ps0 ps1 : List PStmt} {o : Och}

theorem closeS_of_open {v : Och × CSt × List PStmt} (h : openAt e s ss st ps = some v) :
    closeS e s ss st ps = none := by
  cases s with
  | match_ => rfl
  | _ => cases h

/-- **Into a chain**: the block is walked from its open chain. -/
theorem ckL_open (hd : drain e st ps = (st0, ps0)) (ho : openAt e s ss st0 ps0 = some (o, st1, ps1)) :
    ckL e (s :: ss) st ps = ckO e (s :: ss) o st1 ps1 := by
  rw [ckL, ckO, hd]
  simp only [closeS_of_open ho, ho]

/-- Draining twice is draining once. -/
theorem drain_drain (e : Env) (st : CSt) (ps : List PStmt) :
    drain e (drain e st ps).1 (drain e st ps).2 = drain e st ps := by
  fun_induction drain e st ps <;> first
    | assumption
    | (rw [drain.eq_def]; done)
    | (rw [drain.eq_def]; simp_all)

/-- A block's walk starts by draining. -/
theorem ckL_drain (ss : List Stmt) (st : CSt) (ps : List PStmt) :
    ckL e ss (drain e st ps).1 (drain e st ps).2 = ckL e ss st ps := by
  cases ss <;> simp only [ckL, drain_drain]

theorem leLen_append {α β : Type} : ∀ (as : List α) (bs cs : List β), leLen as bs = true → leLen as (bs ++ cs) = true
  | [], _, _, _ => rfl
  | _ :: as, _ :: bs, cs, h => leLen_append as bs cs h
  | _ :: _, [], _, h => by cases h

theorem openAt_append {ss2 : List Stmt} {v : Och × CSt × List PStmt} (h : openAt e s ss st ps = some v) :
    openAt e s (ss ++ ss2) st ps = some v := by
  unfold openAt at h ⊢
  split at h
  · split at h
    · rw [Bool.cond_eq_ite] at h
      split at h
      · next hb =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
        simp only [h1, h2, h3, h4, h5, leLen_append _ _ ss2 h6, Bool.and_self, Bool.cond_true, h]
      · cases h
    · cases h
  · cases h

/-- Where a chain opens, `ckS` refuses the statement. -/
theorem ckS_of_open {v : Och × CSt × List PStmt} (h : openAt e s ss st ps = some v) (st0 : CSt) :
    ckS e s st0 ps = none := by
  unfold openAt at h
  split at h
  · split at h
    · rw [ckS]
      intro _ _ _ _ _ _ _ _ _ h; cases h
    · cases h
  · cases h

/-! ## The function -/

/-- **A function's check from its parts.** -/
theorem checkC_of {G : Given} {fn : Core.Fn} {pf : PFn} {W : Nat} {st st1 : CSt}
    (h2 : Nat.ble 2 pf.frameSize = true) (hb : belowB pf.frameSize (blockOps pf.body 0) = true)
    (ha : addrL (envOf G fn pf) fn.body = true)
    (ht : tmpSet (envOf G fn pf) (Stmt.tmpsList fn.body) 3 = some W)
    (hp : initP (envOf G fn pf) fn.params 2 ⟨W, 0, 0, {}, {}⟩ = some st)
    (hs : initSelf (envOf G fn pf) st = some st1)
    (hw : ckL (envOf G fn pf) fn.body st1 pf.body = some .ret) : checkC G fn pf = true := by
  have h2' : Nat.ble 2 (envOf G fn pf).size = true := h2
  have hb' : belowB (envOf G fn pf).size (blockOps pf.body 0) = true := hb
  unfold checkC
  simp only [h2', hb', ha, ht, hp, hs, hw, Bool.and_self]

end
end LeanVM.Compiler.CheckC
