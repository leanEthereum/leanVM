/-
  LeanVM.Compiler.Check.Complete.Fast.Slow

  What the fast check's short cuts use of `checkC`.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Slices

/-!
# What the short cuts of `CheckF.lean` use of `checkC`

How `drain` leaves the rest of the state, and the step of `atomC` where a cell's definition is already there.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

variable {e : Env} {s : CSt}

theorem testBit_or (S c n : Nat) : (S ||| 1 <<< c).testBit n = (S.testBit n || decide (n = c)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [eq_comm]

theorem drain_K (e : Env) (s : CSt) (ps : List PStmt) : (drain e s ps).1.K = s.K := by
  fun_induction drain e s ps <;> simp_all [CSt.df, CSt.wr]

theorem drain_W (e : Env) (s : CSt) (ps : List PStmt) {c : Nat} (h : s.W.testBit c = true) :
    (drain e s ps).1.W.testBit c = true ∧ (drain e s ps).1.D.get? c = s.D.get? c := by
  fun_induction drain e s ps <;> first
    | exact ⟨h, rfl⟩
    | (rename_i hc ih
       simp only [Bool.and_eq_true, fr, Bool.not_eq_true'] at hc
       have := ih (by simp [CSt.df, CSt.wr, h])
       refine ⟨this.1, this.2.trans ?_⟩
       simp only [CSt.df, CSt.wr, NMap.get?_insert]
       split
       · next hx => subst hx; simp_all
       · rfl)

theorem drain_know (e : Env) (s : CSt) (ps : List PStmt) (v : V) :
    drain e (s.know v) ps = ((drain e s ps).1.know v, (drain e s ps).2) := by
  fun_induction drain e s ps <;> (conv_lhs => rw [drain.eq_def]) <;>
    simp_all [fr, CSt.know, CSt.wr, CSt.df, -Nat.blt_eq]

theorem know_know (s : CSt) (v : V) : (s.know v).know v = s.know v := by
  simp [CSt.know, Nat.lor_assoc]

theorem joinV_eq (e : Env) (s : CSt) (ss : List Stmt) (d : V) : joinV e s ss d = s ∨ joinV e s ss d = s.know d := by
  unfold joinV
  repeat' (first | (rw [Bool.cond_eq_ite]; split) | split)
  all_goals simp

theorem joinV_known (ss : List Stmt) {d : V} (h : s.K.testBit d.idx = true) : joinV e s ss d = s := by
  simp [joinV, h]

theorem joinV_fresh (ss : List Stmt) {d : V} {c : Nat} (hc : cellV e d = some c) (h : s.L.testBit c = false) :
    joinV e s ss d = s := by
  unfold joinV
  simp only [hc, h, Bool.cond_eq_ite]
  split <;> rfl

theorem know_known {s : CSt} {v w : V} (h : s.known v = true) : (s.know w).known v = true := by
  simp only [CSt.known, CSt.know, Bool.and_eq_true, testBit_or, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, Or.inl h.2⟩

end
end LeanVM.Compiler.CheckC
