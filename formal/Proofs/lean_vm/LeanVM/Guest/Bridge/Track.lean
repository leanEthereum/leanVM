/-
  LeanVM.Guest.Bridge.Track

  The tree track: a stack of call instances of the honest tree, each at a body position, whose moves follow the paths and keep the entries popped so far followed by the frames' remainders equal to the tree's pops.
-/

module

public import LeanVM.Guest.Pops
import LeanVM.Guest.Memory.PopsNil
public import LeanVM.Core.StmtsAppend
public import LeanVM.Core.Memory.Placed

/-!
# The tree track

What the reference run does, read on the honest tree `T`, statement by statement. A frame of the track (`Ent`) is a placed call instance (`Inst`: its tree, frame, cursor, callees' frames and buffers' bases), its function, its **body position** (the statements left to run, `pos`), the events of its path already run and left (`pre`, `es`) and the buffers it has allocated (`nb`, counted apart: the compiler hoists allocations). Its calls made are those of `pre`, so its next callee is `kids[nc]`.

A frame's **remainder** is what is left of its pops: its events left, its callees not yet called spliced in.

`Move`: one statement at the top frame's position: an atom (popping its entry), a branch (to the side `σ` takes), a `match` (to the arm the path takes), a `callIf` not taken (a phantom), a call, a taken `callIf` or a dispatch (pushing the callee, the instance at `kids[nc]`, at its body), a loop's tail call (the callee replacing the frame), a return (popping), a buffer allocated.

What it gives at the top frame: `pops_next`, a witness hint at the position is the entry after `done` in `T.pops`, so the next of its stream wherever pushes agree with the pops stream by stream; `alloc_at`, the `nb`-th allocation of the path lands at the instance's `nb`-th buffer base, the cursor plus the sizes before it.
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
