/-
  LeanVM.Guest.CoreMode.Fn.level_queries.Sem

  `level_queries`' semantic contracts' obligations (`CoreMode.SemF`): its callees' contracts meet.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.B1.Whir.HelperT

/-!
# `level_queries`: its callees' contracts

`level_queries` has no semantic contract of its own. Of its callees only `opening_queries` has one, which asks
nothing at entry and leaves every query's fold written (`oqSem`).

* `callsIn p ss`: a block of atoms and calls, each call meeting `p`; such a block is straight-line, and an event of
  it is an atom of it or a call meeting `p` (`callsIn_evs`);
* `lqBodyA_split`: the body around its `opening_queries` call;
* `lq_semF`: the obligations, for every specialization: no callee's contract asks anything at its call.
-/

namespace LeanVM.Guest.CoreMode.Own.level_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (merkleCapName)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.CoreMode.Own.opening_queries (oqSem)

@[expose] public section

/-- **A block of atoms and calls**, each call meeting `p`. -/
def callsIn (p : FnId → List V → List V → Bool) (ss : List Stmt) : Bool :=
  ss.all fun s ↦ match s with
    | .atom _ => true
    | .call f a r => p f a r
    | _ => false

/-- `level_queries`' body before its `opening_queries` call: the cap and its flags hinted, the cap checked to its
root, the counts. -/
def lqPre (q base cd : ℕ) : List Stmt :=
  osHeap (4 * 2 ^ cd) 6 ⧺ [.atom (.hint (.witness "merkle_caps" (.heap (.n lqCap) 0 (4 * 2 ^ cd))))] ⧺
    osHeap (2 ^ (cd + 1)) 8 ⧺ [.atom (.hint (.witness "merkle_cap_active" (.heap (.n 9) 0 (2 ^ (cd + 1)))))] ⧺
    [.call (merkleCapName cd) [.n lqCap, .n 9] [.n lqRoot, .n (lqRoot + 1)],
      osCst 12 (gw (2 ^ (cd + 1))), osMul lqCapL lqCap 12, osCst 14 (gw (2 ^ cd)), osMul lqFlagsL 9 14,
      osCst lqItersG (gw (lqIters q base)), osCst lqOddG (gw (lqOdd q base)), osCst lqLast (gw (q - 1))]

/-- Its `opening_queries` call's arguments. -/
def lqOqArgs : List V :=
  [.n lqCapL, .n lqFlagsL, .n 1, .n 3, .n 5, .n lqItersG, .n lqOddG, .n lqLast, .n 4]

/-- Its body after its `opening_queries` call, but its return. -/
def lqPost (q mu nhs hbits fin : ℕ) : List Stmt :=
  (if fin = 1 then [osCst 19 (gw q), .call (finalFoldsName mu nhs hbits) [.n 3, .n 2, .n 19] []] else []) ⧺
    [osCp (19 + fin) lqRoot, osCp (19 + fin + 1) (lqRoot + 1)] ⧺
    (osPowSteps 0 (osPowDigits q) 0 (19 + fin + 2)).1 ⧺
    [osCp (19 + fin + 2 + osPowLen q) (osPowSteps 0 (osPowDigits q) 0 (19 + fin + 2)).2]

end

public section

theorem callsIn_append {p : FnId → List V → List V → Bool} {ss ts : List Stmt} :
    callsIn p (ss ++ ts) = (callsIn p ss && callsIn p ts) := List.all_append

/-- A block of atoms and calls is straight-line. -/
theorem callsIn_straight {p : FnId → List V → List V → Bool} {ss : List Stmt} (h : callsIn p ss = true) :
    ss.all Stmt.straight = true := by
  rw [List.all_eq_true]
  intro s hs
  have := List.all_eq_true.mp h s hs
  cases s <;> first | rfl | cases this

/-- **An event of a block of atoms and calls**: an atom of it, or a call meeting `p`. -/
theorem callsIn_evs {p : FnId → List V → List V → Bool} {ss : List Stmt} (h : callsIn p ss = true) {σ : Val}
    {e : Ev} (he : e ∈ ss.flatMap (slEvs σ)) :
    (∃ a, e = .atom a ∧ Stmt.atom a ∈ ss) ∨ ∃ f a r, e = .call f a r ∧ p f a r = true := by
  obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
  have hp := List.all_eq_true.mp h s hs
  cases s with
  | atom a => rw [slEvs, List.mem_singleton] at hes; exact .inl ⟨a, hes, hs⟩
  | call f a r => rw [slEvs, List.mem_singleton] at hes; exact .inr ⟨f, a, r, hes, hp⟩
  | _ => cases hp

theorem callsIn_powSteps (p : FnId → List V → List V → Bool) (x : ℕ) :
    ∀ ds acc k, callsIn p (osPowSteps x ds acc k).1 = true := by
  intro ds
  induction ds with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    intro acc k
    cases d
    · simpa [osPowSteps, callsIn] using ih k (k + 1)
    · simpa [osPowSteps, callsIn] using ih (k + 1) (k + 2)

/-- **`level_queries`' body around its `opening_queries` call.** -/
theorem lqBodyA_split (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    lqBodyA q base folds leaf d cd mu nhs hbits fin =
      lqPre q base cd ++ .call (oqName base folds leaf (d - cd)) lqOqArgs [] :: lqPost q mu nhs hbits fin := by
  simp only [lqBodyA, lqCalls, lqPre, lqPost, lqOqArgs, List.append_assoc, List.cons_append, List.nil_append]

/-- Its last query's word, a constant before its `opening_queries` call. -/
theorem lqLast_mem (q base cd : ℕ) : Stmt.atom (.const (.n lqLast) (gw (q - 1))) ∈ lqPre q base cd := by
  simp [lqPre]

theorem lqPre_calls (q base cd : ℕ) :
    callsIn (fun f a _ ↦ f == merkleCapName cd && a.length == 2) (lqPre q base cd) = true := by
  simp [lqPre, osHeap, callsIn]

theorem lqPost_calls (q mu nhs hbits fin : ℕ) :
    callsIn (fun f _ _ ↦ f == finalFoldsName mu nhs hbits) (lqPost q mu nhs hbits fin) = true := by
  unfold lqPost
  rw [callsIn_append, callsIn_append, callsIn_append, callsIn_powSteps]
  by_cases hf : fin = 1 <;> simp [hf, callsIn]

/-- **`level_queries`' obligations**: for core data whose body is a specialization's template, with no contract of
its own nor of its cap check and its final level's check, `opening_queries`' contract, and no run exempt from the static
checks. -/
theorem lq_semF {rd : Reader} {Cf : CFun} {σ : Val} {q base folds leaf d cd mu nhs hbits fin : ℕ}
    (hbody : Cf.fn.body = lqBody q base folds leaf d cd mu nhs hbits fin) (hsm : Cf.sm Cf.fn.id = none)
    (hoq : Cf.sm (oqName base folds leaf (d - cd)) = some oqSem)
    (hcap : Cf.sm (merkleCapName cd) = none) (hff : Cf.sm (finalFoldsName mu nhs hbits) = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hst : (lqBodyA q base folds leaf d cd mu nhs hbits fin).all Stmt.straight = true := by
    rw [lqBodyA_split]
    simp only [List.all_append, List.all_cons, callsIn_straight (lqPre_calls q base cd),
      callsIn_straight (lqPost_calls q mu nhs hbits fin), Stmt.straight, Bool.and_self]
  have hw : walk σ Cf.fn.body = .ret ((lqPre q base cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) lqOqArgs [] :: (lqPost q mu nhs hbits fin).flatMap (slEvs σ))
      [.n (19 + fin), .n (20 + fin), .n (21 + fin + osPowLen q)] := by
    rw [hbody, lqBody, walk_straight σ _ _ hst, lqBodyA_split]
    simp only [List.flatMap_append, List.flatMap_cons, slEvs, List.cons_append, List.nil_append]
  refine
    { own := fun S hS ↦ (by rw [hsm] at hS; cases hS)
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun _ _ _ _ S _ hS ↦ (by rw [hsm] at hS; cases hS)
      ret := fun es vs S _ hS ↦ (by rw [hsm] at hS; cases hS)
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  rw [hw, Out.ret.injEq] at hwk
  obtain ⟨hes, -⟩ := hwk
  have hmem : Ev.call g args rets ∈ (lqPre q base cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) lqOqArgs [] :: (lqPost q mu nhs hbits fin).flatMap (slEvs σ) := by
    rw [hes]
    exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_append.mp hmem with h | h
  · -- the cap's check: no contract
    rcases callsIn_evs (lqPre_calls q base cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
    · cases ha
    · obtain ⟨rfl, -, -⟩ := Ev.call.inj he
      rw [Bool.and_eq_true, beq_iff_eq] at hp
      rw [hp.1, hcap] at hS
      cases hS
  rcases List.mem_cons.mp h with h | h
  · -- `opening_queries`: no entry set
    obtain ⟨rfl, rfl, rfl⟩ := Ev.call.inj h
    rw [hoq, Option.some.injEq] at hS
    subst hS
    exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
  · -- the final level's check: no contract
    rcases callsIn_evs (lqPost_calls q mu nhs hbits fin) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
    · cases ha
    · obtain ⟨rfl, -, -⟩ := Ev.call.inj he
      rw [beq_iff_eq] at hp
      rw [hp, hff] at hS
      cases hS

end

end LeanVM.Guest.CoreMode.Own.level_queries
