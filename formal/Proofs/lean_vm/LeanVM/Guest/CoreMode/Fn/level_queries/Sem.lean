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
* `lqBodyR_split`: the body around its two calls;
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

/-- `level_queries`' head (`lqHead`) from the end of its eq table. -/
abbrev lqH (q base folds cd : ℕ) := lqHead q base folds cd (eqEnd folds)

/-- The first value past the head. -/
abbrev lqE (q base folds cd : ℕ) : ℕ := (lqH q base folds cd).2.2.2.2.2.2.2

/-- `level_queries`' body before its `opening_queries` call: the eq table, then the head. -/
def lqPre (q base folds cd : ℕ) : List Stmt := eqTreeT folds ⧺ (lqH q base folds cd).1

/-- Its `opening_queries` call's arguments. -/
def lqOqArgs (q base folds cd : ℕ) : List V :=
  [.n (lqH q base folds cd).2.2.2.2.1, .n (lqH q base folds cd).2.2.2.2.2.1,
    .n (lqH q base folds cd).2.2.2.2.2.2.1, .n 3, .n 5, .n (lqItersG (eqEnd folds)), .n (lqH q base folds cd).2.1,
    .n (lqH q base folds cd).2.2.2.1, .n 4]

/-- Its body between its `opening_queries` and `level_repeats` calls. -/
def lqMid (q base folds cd : ℕ) : List Stmt :=
  [osCst (lqE q base folds cd) (gw q),
    osMul (lqE q base folds cd) (lqE q base folds cd + 1) (lqH q base folds cd).2.2.1,
    osCst (lqE q base folds cd + 2) (gw (q - 1))]

/-- Its `level_repeats` call's arguments. -/
def lqLrpArgs (q base folds cd : ℕ) : List V :=
  [.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)]

/-- Its body after its `level_repeats` call, but its return. -/
def lqPost (q base folds cd mu fin : ℕ) : List Stmt :=
  let e := lqE q base folds cd
  let f := e + 3 + fin
  let pw := osPowSteps 0 (osPowDigits q) 0 (f + 2)
  (if fin = 1 then [osCst (e + 3) (gw q), .call (finalFoldsName mu) [.n 3, .n 2, .n (e + 3)] []] else []) ⧺
    ([osCp f (lqRoot base (eqEnd folds)), osCp (f + 1) (lqRoot base (eqEnd folds) + 1)] ⧺
    (pw.1 ⧺ [osCp (f + 2 + osPowLen q) pw.2]))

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
theorem lqBodyR_split (q base folds leaf d cd mu fin : ℕ) :
    (lqBodyR q base folds leaf d cd mu fin).1 =
      lqPre q base folds cd ++ .call (oqName base folds leaf (d - cd)) (lqOqArgs q base folds cd) [] ::
        (lqMid q base folds cd ++ .call levelRepeatsName (lqLrpArgs q base folds cd) [] ::
          lqPost q base folds cd mu fin) := by
  simp only [lqBodyR, lqPre, lqMid, lqPost, lqOqArgs, lqLrpArgs, lqH, lqE, List.append_assoc,
    List.cons_append, List.nil_append]

theorem eqLevels_calls (p : FnId → List V → List V → Bool) :
    ∀ (f t k : ℕ), callsIn p (eqLevels t f k) = true
  | 0, _, _ => rfl
  | f + 1, t, k => by
    rw [eqLevels, callsIn_append, eqLevels_calls p f]
    simp [eqLevel, callsIn]

theorem eqwT_calls (p : FnId → List V → List V → Bool) (n k : ℕ) : callsIn p (eqwT n k).1 = true := by
  unfold eqwT; split_ifs <;> rfl

theorem lqPre_calls (q base folds cd : ℕ) :
    callsIn (fun f a _ ↦ f == merkleCapName cd && a.length == 2) (lqPre q base folds cd) = true := by
  simp only [lqPre, eqTreeT, callsIn_append, eqLevels_calls, Bool.and_true]
  by_cases hb : base = 1 <;>
    simp only [lqH, lqHead, hb, ↓reduceIte, callsIn_append, eqwT_calls, Bool.and_true] <;>
    simp [osHeap, callsIn]

theorem lqMid_calls (q base folds cd : ℕ) : callsIn (fun _ _ _ ↦ false) (lqMid q base folds cd) = true := rfl

theorem lqPost_calls (q base folds cd mu fin : ℕ) :
    callsIn (fun f _ _ ↦ f == finalFoldsName mu) (lqPost q base folds cd mu fin) = true := by
  unfold lqPost
  rw [callsIn_append, callsIn_append, callsIn_append, callsIn_powSteps]
  by_cases hf : fin = 1 <;> simp [hf, callsIn]

/-- The last query's word, a constant of the body before the `opening_queries` call. -/
theorem lqLast_mem (q base folds cd : ℕ) :
    Stmt.atom (.const (.n (lqH q base folds cd).2.2.2.1) (gw (q - 1))) ∈ lqPre q base folds cd := by
  unfold lqPre
  refine List.mem_append_right _ ?_
  by_cases hb : base = 1 <;> simp [lqH, lqHead, hb]

/-- **`level_queries`' obligations**: for core data whose body is a specialization's template, with no contract of
its own nor of its cap check and its final level's check, `opening_queries`' and `level_repeats`' contracts, and no run
exempt from the static checks. -/
theorem lq_semF {rd : Reader} {Cf : CFun} {σ : Val} {q base folds leaf d cd mu fin : ℕ}
    (hbody : Cf.fn.body = lqBody q base folds leaf d cd mu fin) (hsm : Cf.sm Cf.fn.id = none)
    (hoq : Cf.sm (oqName base folds leaf (d - cd)) = some oqSem) (hlrp : Cf.sm levelRepeatsName = some lrpSem)
    (hcap : Cf.sm (merkleCapName cd) = none) (hff : Cf.sm (finalFoldsName mu) = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) : SemF Cf rd σ := by
  have hst : (lqBodyR q base folds leaf d cd mu fin).1.all Stmt.straight = true := by
    rw [lqBodyR_split]
    simp only [List.all_append, List.all_cons, callsIn_straight (lqPre_calls q base folds cd),
      callsIn_straight (lqMid_calls q base folds cd), callsIn_straight (lqPost_calls q base folds cd mu fin),
      Stmt.straight, Bool.and_self]
  have hw : walk σ Cf.fn.body = .ret ((lqPre q base folds cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs q base folds cd) [] :: ((lqMid q base folds cd).flatMap (slEvs σ) ++
        Ev.call levelRepeatsName (lqLrpArgs q base folds cd) [] ::
          (lqPost q base folds cd mu fin).flatMap (slEvs σ)))
      ((lqBodyR q base folds leaf d cd mu fin).2.map V.n) := by
    rw [hbody, lqBody, walk_straight σ _ _ hst, lqBodyR_split]
    simp only [List.flatMap_append, List.flatMap_cons, slEvs, List.cons_append, List.nil_append]
  -- the last query's word at both calls
  have hlast : σ (.n (lqH q base folds cd).2.2.2.1) = gw (q - 1) :=
    hholds _ _ hw (.atom (.const (.n (lqH q base folds cd).2.2.2.1) (gw (q - 1))))
      (List.mem_append_left _ (atom_mem_slEvs (lqLast_mem q base folds cd)))
  have hmid : σ (.n (lqE q base folds cd + 2)) = gw (q - 1) :=
    hholds _ _ hw (.atom (.const (.n (lqE q base folds cd + 2)) (gw (q - 1)))) (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (atom_mem_slEvs (by simp [lqMid])))))
  -- the `level_repeats` call is not among the events before it
  have hnot : Ev.call levelRepeatsName (lqLrpArgs q base folds cd) [] ∉ (lqPre q base folds cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs q base folds cd) [] :: (lqMid q base folds cd).flatMap (slEvs σ) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases callsIn_evs (lqPre_calls q base folds cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
      · cases ha
      · obtain ⟨-, rfl, -⟩ := Ev.call.inj he
        simp [lqLrpArgs] at hp
    · rcases List.mem_cons.mp h with h | h
      · have := congrArg List.length (Ev.call.inj h).2.1
        simp [lqLrpArgs, lqOqArgs] at this
      · rcases callsIn_evs (lqMid_calls q base folds cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, -, hp⟩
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
  have hmem : Ev.call g args rets ∈ (lqPre q base folds cd).flatMap (slEvs σ) ++
      Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs q base folds cd) [] :: ((lqMid q base folds cd).flatMap (slEvs σ) ++
        Ev.call levelRepeatsName (lqLrpArgs q base folds cd) [] :: (lqPost q base folds cd mu fin).flatMap (slEvs σ)) := by
    rw [hes]
    exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_append.mp hmem with h | h
  · -- the cap's check: no contract
    rcases callsIn_evs (lqPre_calls q base folds cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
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
  · rcases callsIn_evs (lqMid_calls q base folds cd) h with ⟨a, ha, -⟩ | ⟨f, a, r, -, hp⟩
    · cases ha
    · cases hp
  rcases List.mem_cons.mp h with h | h
  · -- `level_repeats`: its entry set is `opening_queries`' return set
    obtain ⟨rfl, rfl, rfl⟩ := Ev.call.inj h
    rw [hlrp, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inr ⟨_, lqOqArgs q base folds cd, [], oqSem, ?_, hoq, ?_⟩)⟩
    · refine (prefix_of_mem (la := (lqPre q base folds cd).flatMap (slEvs σ) ++
        Ev.call (oqName base folds leaf (d - cd)) (lqOqArgs q base folds cd) [] :: (lqMid q base folds cd).flatMap (slEvs σ))
        (by rw [← hes, List.append_assoc, List.cons_append]) hnot).1 _ (List.mem_append_right _ List.mem_cons_self)
    · obtain ⟨m, hm, e, ho⟩ := hy
      have e : σ (.n (lqE q base folds cd + 2)) = Protocol.Verifier.gen ^ m := e
      have ho : Opened rd (σ (.n 3)) (m + 1) y := ho
      exact ⟨m, hm, (hlast.trans hmid.symm).trans e, ho⟩
  · -- the final level's check: no contract
    rcases callsIn_evs (lqPost_calls q base folds cd mu fin) h with ⟨a, ha, -⟩ | ⟨f, a, r, he, hp⟩
    · cases ha
    · obtain ⟨rfl, -, -⟩ := Ev.call.inj he
      rw [beq_iff_eq] at hp
      rw [hp, hff] at hS
      cases hS

end

end LeanVM.Guest.CoreMode.Own.level_queries
