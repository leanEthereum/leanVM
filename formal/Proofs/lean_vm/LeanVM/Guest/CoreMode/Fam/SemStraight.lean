/-
  LeanVM.Guest.CoreMode.Fam.SemStraight

  The semantic contracts' obligations (`CoreMode.SemF`) of a function whose body is straight-line.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.Memory.Straight

/-!
# A straight-line body's obligations

A body of atoms, calls and conditional calls before its `ret` has one path, whose events are its
statements' (`Memory.walk_straight`). So the obligations of its semantic contract are facts about
its statements:

* `call_mem_slEvs`: a call event is a call statement's, or a conditional call's whose condition is
  not zero;
* `straight_atom`: its atoms hold where its path's events do;
* `straight_semF`: the obligations, where the contracts of the functions it calls need no cell at
  entry, no run is exempt from the static checks, and each cell of the return set is written by an
  event of the path or is in the semantic return set of a call event.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

public section

variable {σ : Val}

/-- **A call event of a straight-line block**: a call statement's, or a conditional call's whose
condition is not zero. -/
theorem call_mem_slEvs {ss : List Stmt} {g : FnId} {args rets : List V}
    (h : Ev.call g args rets ∈ ss.flatMap (slEvs σ)) :
    Stmt.call g args rets ∈ ss ∨ ∃ c, Stmt.callIf c g args ∈ ss ∧ rets = [] ∧ σ c ≠ 0 := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  cases s
  case call f as rs =>
    simp only [slEvs, List.mem_singleton, Ev.call.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact .inl hs
  case callIf c f as =>
    by_cases hc : σ c = 0
    · simp [slEvs, hc] at he
    · simp only [slEvs, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        Ev.call.injEq, reduceCtorEq,
        false_or] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact .inr ⟨c, hs, rfl, hc⟩
  all_goals simp [slEvs] at he

/-- A call statement's event. -/
theorem call_slEvs_mem {ss : List Stmt} {f : FnId} {args rets : List V}
    (hs : Stmt.call f args rets ∈ ss) :
    Ev.call f args rets ∈ ss.flatMap (slEvs σ) :=
  List.mem_flatMap.mpr ⟨_, hs, by simp [slEvs]⟩

/-- A conditional call's event, its condition not zero. -/
theorem callIf_slEvs_mem {ss : List Stmt} {c : V} {f : FnId} {args : List V}
    (hs : Stmt.callIf c f args ∈ ss) (hc : σ c ≠ 0) : Ev.call f args [] ∈ ss.flatMap (slEvs σ) :=
  List.mem_flatMap.mpr ⟨_, hs, by simp [slEvs, hc]⟩

/-- **A straight-line body's atoms hold** where its path's events do. -/
theorem straight_atom {rd : Reader} {body pre : List Stmt} {vs0 : List V}
    (hst : pre.all Stmt.straight = true) (hbody : body = pre ++ [.ret vs0])
    (hh : ∀ es vs, walk σ body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) {a : Atom}
    (ha : Stmt.atom a ∈ pre) : a.Holds rd σ :=
  hh _ _ (by rw [hbody]; exact walk_straight σ vs0 pre hst) _ (atom_mem_slEvs ha)

/-- **A straight-line body's obligations**, its statements `pre` before `ret vs0`, its contract `S`:
where the contract of each function it calls, its own included, has the call's slot counts and needs
no cell at entry (`hcall`), no run is exempt from the static checks, and each cell of the return set
is written by an event of the path (`EvWS`: an atom's write, `atom_mem_slEvs`, or a cell or run a
call's heap signature guarantees) or is in the semantic return set of a call event (`hret`). -/
theorem straight_semF {rd : Reader} {Cf : CFun} {pre : List Stmt} {vs0 : List V} {S : SemC}
    (hst : pre.all Stmt.straight = true) (hbody : Cf.fn.body = pre ++ [.ret vs0])
    (hsm : Cf.sm Cf.fn.id = some S) (hnp : S.np = Cf.fn.params.length) (hnr : S.nr = vs0.length)
    (hcall : ∀ g args rets, Ev.call g args rets ∈ pre.flatMap (slEvs σ) → ∀ S', Cf.sm g = some S' →
      S'.np = args.length ∧ S'.nr = rets.length ∧ ∀ y, ¬ S'.pre rd (args.map σ) y)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hret : ∀ y, S.post rd (Cf.fn.params.map σ ++ vs0.map σ) y →
      (∃ e ∈ pre.flatMap (slEvs σ), EvWS Cf.sigOf rd σ e y) ∨
        ∃ g args rets S', Ev.call g args rets ∈ pre.flatMap (slEvs σ) ∧ Cf.sm g = some S' ∧
          S'.post rd ((args ++ rets).map σ) y) :
    SemF Cf rd σ := by
  have hw : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → es = pre.flatMap (slEvs σ) ∧ vs = vs0 :=
    fun {es vs} h ↦ by
      rw [hbody, walk_straight σ vs0 pre hst, Out.ret.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
  refine
    { own := fun T hT ↦ ?_
      call := fun t g _ _ p args rets es vs T hwk hT ↦ ?_
      tail := fun p args es vs T hwk hT ↦ ?_
      ret := fun es vs T hwk hT y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hT
    subst hT
    exact ⟨hnp, fun es vs hwk ↦ by rw [(hw hwk).2]; exact hnr⟩
  · -- a callee's contract needs no cell at entry
    have he : Ev.call g args rets ∈ pre.flatMap (slEvs σ) := by
      rw [← (hw hwk).1]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hcall g args rets he T hT
    exact ⟨h1, h2, fun y hy ↦ absurd hy (h3 y)⟩
  · -- nor does its own
    have he : Ev.call Cf.fn.id args [] ∈ pre.flatMap (slEvs σ) := by
      rw [← (hw hwk).1]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hcall _ args [] he T hT
    exact ⟨h1, h2, fun y hy ↦ absurd hy (h3 y)⟩
  · -- the return set: an atom's write, or a call's return set
    rw [hsm, Option.some.injEq] at hT
    subst hT
    obtain ⟨rfl, rfl⟩ := hw hwk
    rcases hret y hy with ⟨e, he, hwr⟩ | ⟨g, args, rets, S', he, hS', hp⟩
    · exact .inl (.inr ⟨e, he, hwr⟩)
    · exact .inr (.inl (.inr ⟨g, args, rets, S', he, hS', hp⟩))

end

end LeanVM.Guest.CoreMode
