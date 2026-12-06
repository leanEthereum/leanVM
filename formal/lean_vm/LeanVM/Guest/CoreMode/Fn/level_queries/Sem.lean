/-
  LeanVM.Guest.CoreMode.Fn.level_queries.Sem

  `level_queries`' semantic contracts' obligations (`CoreMode.SemF`): its callees' contracts meet.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.Fn.level_repeats.Data
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.B1.Whir.HelperT

/-!
# `level_queries`: the opened queries' folds, from `opening_queries` to `level_repeats`

`level_queries` has no semantic contract of its own. It calls `opening_queries`, which guarantees the opened queries'
folds written (`oqSem`), then `level_repeats`, which needs them (`lrpSem`): both name the level by the queries'
records and the last query's word, the same constant at both calls.

* `callsIn p ss`: a block of atoms and calls, each call meeting `p`; such a block is straight-line, and an event of
  it is an atom of it or a call meeting `p` (`callsIn_evs`);
* `lqBodyA_split`: the body around its two calls;
* `lq_semF`: the obligations, for every specialization: `level_repeats`' entry set at its call is `opening_queries`'
  return set, whose call is among the events before.
-/

namespace LeanVM.Guest.CoreMode.Own.level_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (merkleCapName)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.CoreMode.Own.level_repeats (lrpSem)
open LeanVM.Guest.CoreMode.Own.opening_queries (oqSem prefix_of_mem)

@[expose] public section

/-- **A block of atoms and calls**, each call meeting `p`. -/
def callsIn (p : FnId → List V → List V → Bool) (ss : List Stmt) : Bool :=
  ss.all fun s ↦ match s with
    | .atom _ => true
    | .call f a r => p f a r
    | _ => false

/-- `level_queries`' body before its `opening_queries` call. -/
def lqPre (q base cd : ℕ) : List Stmt :=
  osHeap (4 * 2 ^ cd) 6 ⧺ [.atom (.hint (.witness "merkle_caps" (.heap (.n lqCap) 0 (4 * 2 ^ cd))))] ⧺
    osHeap (2 ^ (cd + 1)) 8 ⧺ [.atom (.hint (.witness "merkle_cap_active" (.heap (.n 9) 0 (2 ^ (cd + 1)))))] ⧺
    lqHead q base cd

/-- Its `opening_queries` call's arguments. -/
def lqOqArgs (base : ℕ) : List V :=
  [.n (lqCapL base), .n (lqFlagsL base), .n 1, .n 3, .n 5, .n lqItersG, .n (lqOddG base), .n (lqLast base), .n 4]

/-- Its body between its `opening_queries` and `level_repeats` calls. -/
def lqMid (q base : ℕ) : List Stmt :=
  [osCst (lqAll base) (gw q), osMul (lqAll base) (lqAll base + 1) (lqDistinct base),
    osCst (lqAll base + 2) (gw (q - 1))]

/-- Its `level_repeats` call's arguments. -/
def lqLrpArgs (base : ℕ) : List V := [.n 3, .n (lqAll base + 1), .n (lqAll base + 2)]

/-- Its body after its `level_repeats` call, but its return. -/
def lqPost (q base mu nhs hbits fin : ℕ) : List Stmt :=
  (if fin = 1 then
      [osCst (lqAll base + 3) (gw q), .call (finalFoldsName mu nhs hbits) [.n 3, .n 2, .n (lqAll base + 3)] []]
    else []) ⧺
    [osCp (lqAll base + 3 + fin) (lqRoot base), osCp (lqAll base + 3 + fin + 1) (lqRoot base + 1)] ⧺
    (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).1 ⧺
    [osCp (lqAll base + 3 + fin + 2 + osPowLen q) (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).2]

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

/-- **`level_queries`' body around its two calls.** -/
theorem lqBodyA_split (q base folds leaf d cd mu nhs hbits fin : ℕ) :
    lqBodyA q base folds leaf d cd mu nhs hbits fin =
      lqPre q base cd ++ .call (oqName base folds leaf (d - cd)) (lqOqArgs base) [] ::
        (lqMid q base ++ .call levelRepeatsName (lqLrpArgs base) [] :: lqPost q base mu nhs hbits fin) := by
  simp only [lqBodyA, lqCalls, lqPre, lqMid, lqPost, lqOqArgs, lqLrpArgs, List.append_assoc, List.cons_append,
    List.nil_append]

theorem lqPre_calls (q base cd : ℕ) :
    callsIn (fun f a _ ↦ f == merkleCapName cd && a.length == 2) (lqPre q base cd) = true := by
  by_cases hb : base = 1 <;> simp [lqPre, lqHead, hb, osHeap, callsIn]

theorem lqMid_calls (q base : ℕ) : callsIn (fun _ _ _ ↦ false) (lqMid q base) = true := rfl

theorem lqPost_calls (q base mu nhs hbits fin : ℕ) :
    callsIn (fun f _ _ ↦ f == finalFoldsName mu nhs hbits) (lqPost q base mu nhs hbits fin) = true := by
  unfold lqPost
  rw [callsIn_append, callsIn_append, callsIn_append, callsIn_powSteps]
  by_cases hf : fin = 1 <;> simp [hf, callsIn]

/-- The last query's word, a constant of the body before the `opening_queries` call. -/
theorem lqLast_mem (q base cd : ℕ) : Stmt.atom (.const (.n (lqLast base)) (gw (q - 1))) ∈ lqPre q base cd := by
  by_cases hb : base = 1 <;> simp [lqPre, lqHead, lqLast, hb]

/-- **`level_queries`' obligations**: for core data whose body is a specialization's template, with no contract of
its own nor of its cap check and its final level's check, `opening_queries`' and `level_repeats`' contracts, and no run
exempt from the static checks. -/
theorem lq_semF {rd : Reader} {Cf : CFun} {σ : Val} {q base folds leaf d cd mu nhs hbits fin : ℕ}
    (hbody : Cf.fn.body = lqBody q base folds leaf d cd mu nhs hbits fin) (hsm : Cf.sm Cf.fn.id = none)
    (hoq : Cf.sm (oqName base folds leaf (d - cd)) = some oqSem) (hlrp : Cf.sm levelRepeatsName = some lrpSem)
    (hcap : Cf.sm (merkleCapName cd) = none) (hff : Cf.sm (finalFoldsName mu nhs hbits) = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hst : (lqBodyA q base folds leaf d cd mu nhs hbits fin).all Stmt.straight = true := by
    rw [lqBodyA_split]
    simp only [List.all_append, List.all_cons, callsIn_straight (lqPre_calls q base cd),
      callsIn_straight (lqMid_calls q base), callsIn_straight (lqPost_calls q base mu nhs hbits fin),
      Stmt.straight, Bool.and_self]
  have hw : walk σ Cf.fn.body = .ret ((lqPre q base cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs base) [] :: ((lqMid q base).flatMap (slEvs σ) ++
        Ev.call levelRepeatsName (lqLrpArgs base) [] ::
          (lqPost q base mu nhs hbits fin).flatMap (slEvs σ)))
      [.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin), .n (lqAll base + 5 + fin + osPowLen q)] := by
    rw [hbody, lqBody, walk_straight σ _ _ hst, lqBodyA_split]
    simp only [List.flatMap_append, List.flatMap_cons, slEvs, List.cons_append, List.nil_append]
  -- the last query's word at both calls
  have hlast : σ (.n (lqLast base)) = gw (q - 1) :=
    hholds _ _ hw (.atom (.const (.n (lqLast base)) (gw (q - 1))))
      (List.mem_append_left _ (atom_mem_slEvs (lqLast_mem q base cd)))
  have hmid : σ (.n (lqAll base + 2)) = gw (q - 1) :=
    hholds _ _ hw (.atom (.const (.n (lqAll base + 2)) (gw (q - 1)))) (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (atom_mem_slEvs (by simp [lqMid])))))
  -- the `level_repeats` call is not among the events before it
  have hnot : Ev.call levelRepeatsName (lqLrpArgs base) [] ∉ (lqPre q base cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs base) [] :: (lqMid q base).flatMap (slEvs σ) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases callsIn_evs (lqPre_calls q base cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
      · cases ha
      · obtain ⟨-, rfl, -⟩ := Ev.call.inj he
        simp [lqLrpArgs] at hp
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg List.length (Ev.call.inj h).2.1
        simp [lqLrpArgs, lqOqArgs] at this
      · rcases callsIn_evs (lqMid_calls q base) h with ⟨a, ha, -⟩ | ⟨f, a, r, -, hp⟩
        · cases ha
        · cases hp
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
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs base) [] :: ((lqMid q base).flatMap (slEvs σ) ++
        Ev.call levelRepeatsName (lqLrpArgs base) [] :: (lqPost q base mu nhs hbits fin).flatMap (slEvs σ)) := by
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
  rcases List.mem_append.mp h with h | h
  · rcases callsIn_evs (lqMid_calls q base) h with ⟨a, ha, -⟩ | ⟨f, a, r, -, hp⟩
    · cases ha
    · cases hp
  rcases List.mem_cons.mp h with h | h
  · -- `level_repeats`: its entry set is `opening_queries`' return set
    obtain ⟨rfl, rfl, rfl⟩ := Ev.call.inj h
    rw [hlrp, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inr ⟨_, lqOqArgs base, [], oqSem, ?_, hoq, ?_⟩)⟩
    · refine (prefix_of_mem (la := (lqPre q base cd).flatMap (slEvs σ) ++
        Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs base) [] :: (lqMid q base).flatMap (slEvs σ))
        (by rw [← hes, List.append_assoc, List.cons_append]) hnot).1 _ (List.mem_append_right _ List.mem_cons_self)
    · obtain ⟨m, hm, e, ho⟩ := hy
      have e : σ (.n (lqAll base + 2)) = Protocol.Verifier.gen ^ m := e
      have ho : Opened rd (σ (.n 3)) (m + 1) y := ho
      exact ⟨m, hm, (hlast.trans hmid.symm).trans e, ho⟩
  · -- the final level's check: no contract
    rcases callsIn_evs (lqPost_calls q base mu nhs hbits fin) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
    · cases ha
    · obtain ⟨rfl, -, -⟩ := Ev.call.inj he
      rw [beq_iff_eq] at hp
      rw [hp, hff] at hS
      cases hS

end

end LeanVM.Guest.CoreMode.Own.level_queries
