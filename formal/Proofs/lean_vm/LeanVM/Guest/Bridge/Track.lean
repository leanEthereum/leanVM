/-
  LeanVM.Guest.Bridge.Track

  A path's walk (`Core/Memory/Eval.lean`) over the head of a statement list.
-/

module

public import LeanVM.Guest.Pops
import LeanVM.Guest.Memory.PopsNil
public import LeanVM.Core.StmtsAppend
public import LeanVM.Core.Memory.Placed

/-!
# A walk, one statement at a time

The walk (`walk`) of a statement list from its head's own walk, for each statement that is one event, and the parts of a
walk that returns.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-! ## Paths -/

theorem seq_eq_ret {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    (∃ es1 es2, o = .fall es1 ∧ k = .ret es2 vs ∧ es = es1 ++ es2) ∨ o = .ret es vs := by
  cases o with
  | fall es1 =>
    left
    cases k with
    | fall _ => simp [Out.seq, Out.pre] at h
    | ret es2 vs2 =>
      simp only [Out.seq, Out.pre, Out.ret.injEq] at h
      exact ⟨es1, es2, rfl, by rw [h.2], h.1.symm⟩
    | stuck => simp [Out.seq, Out.pre] at h
  | ret => right; simpa [Out.seq] using h
  | stuck => simp [Out.seq] at h

theorem pre_eq_ret {o : Out} {pre es : List Ev} {vs : List V} (h : o.pre pre = .ret es vs) :
    ∃ es', o = .ret es' vs ∧ es = pre ++ es' := by
  cases o with
  | ret es' vs' =>
    simp only [Out.pre, Out.ret.injEq] at h
    exact ⟨es', by rw [h.2], h.1.symm⟩
  | _ => simp [Out.pre] at h

section Walk

variable {σ : Val}

theorem walk_atom_cons (a : Atom) (ps : List Stmt) : walk σ (.atom a :: ps) = (walk σ ps).pre [.atom a] := by
  rw [walk, walk1, Out.seq]

theorem walk_call_cons (f : FnId) (args rets : List V) (ps : List Stmt) :
    walk σ (.call f args rets :: ps) = (walk σ ps).pre [.call f args rets] := by
  rw [walk, walk1, Out.seq]

theorem walk_callIf_cons (c : V) (f : FnId) (args : List V) (ps : List Stmt) :
    walk σ (.callIf c f args :: ps) =
      (walk σ ps).pre [.inK c, if σ c = 0 then .skip f args else .call f args []] := by
  rw [walk, walk1, Out.seq]

theorem walk_dispatch_cons (x : V) (fs : List FnId) (args rets : List V) (ps : List Stmt) :
    walk σ (.dispatch x fs args rets :: ps) = (pick σ x args rets 0 fs).seq (walk σ ps) := by
  rw [walk, walk1]

end Walk

/-! ## Frames -/

variable (P : Core.Program) (rd : Reader)

variable {P rd}

end

end LeanVM.Guest.Bridge
