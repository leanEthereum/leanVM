/-
  LeanVM.Guest.B2C.CplPath

  The paths through a body that returns only at its end.
-/

module

public import LeanVM.Guest.B2C.Tail
public import LeanVM.Guest.Memory.Alloc
public import LeanVM.Guest.Memory.Fresh
import LeanVM.Guest.StmtsAppend

/-!
# Paths through a body

`walk_noRetC`, `atom_on_pathC`, `atoms_last`: a block without `ret` falls through or is stuck, and
on a path that falls through every one of its atoms is an event; a body that passes `lastOkC` is
such a block and a `ret` (`lastOkC_split`). `lastCall_of`: on a path through a loop helper, its
last call is its closing one.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## Paths -/

section Walk

variable {σ : Val}

theorem walk_appendC : ∀ (l l' : List Stmt), walk σ (l ++ l') = (walk σ l).seq (walk σ l')
  | [], l' => by
      rw [List.nil_append, walk]
      cases walk σ l' <;> simp [Out.seq, Out.pre]
  | s :: l, l' => by
      rw [List.cons_append, walk, walk, walk_appendC l l']
      cases walk1 σ s <;> cases walk σ l <;> cases walk σ l' <;>
        simp [Out.seq, Out.pre, List.append_assoc]

theorem pre_noRetC {o : Out} {es : List Ev} (h : (∃ es', o = .fall es') ∨ o = .stuck) :
    (∃ es', o.pre es = .fall es') ∨ o.pre es = .stuck := by
  rcases h with ⟨es', rfl⟩ | rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem pick_noRetC {x : V} {a r : List V} : ∀ (gs : List String) (j : ℕ),
    (∃ es, pick σ x a r j gs = .fall es) ∨ pick σ x a r j gs = .stuck
  | [], _ => Or.inr rfl
  | g :: gs, j => by
    unfold pick
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact pick_noRetC gs (j + 1)

mutual
theorem walk1_noRetC : ∀ (s : Stmt), Stmt.noRet s = true →
    (∃ es, walk1 σ s = .fall es) ∨ walk1 σ s = .stuck
  | .atom _, _ => Or.inl ⟨_, rfl⟩
  | .ite c z n, h => by
      simp only [Stmt.noRet, Bool.and_eq_true] at h
      rw [walk1]
      split_ifs
      · exact pre_noRetC (walk_noRetC z h.1)
      · exact pre_noRetC (walk_noRetC n h.2)
  | .match_ x arms, h => by
      rw [walk1]
      exact walkArms_noRetC x arms 0 h
  | .call .., _ => Or.inl ⟨_, rfl⟩
  | .callIf .., _ => Or.inl ⟨_, rfl⟩
  | .dispatch x gs a r, _ => by rw [walk1]; exact pick_noRetC gs 0
  | .ret _, h => by simp [Stmt.noRet] at h

/-- **A block without `ret` falls through or is stuck.** -/
theorem walk_noRetC : ∀ (ss : List Stmt), Stmt.noRetList ss = true →
    (∃ es, walk σ ss = .fall es) ∨ walk σ ss = .stuck
  | [], _ => Or.inl ⟨[], rfl⟩
  | s :: ss, h => by
      simp only [Stmt.noRetList, Bool.and_eq_true] at h
      rw [walk]
      rcases walk1_noRetC s h.1 with ⟨es, h1⟩ | h1
      · rw [h1]
        exact pre_noRetC (walk_noRetC ss h.2)
      · rw [h1]
        exact Or.inr rfl

theorem walkArms_noRetC (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), Stmt.noRetArms arms = true →
    (∃ es, walkArms σ x j arms = .fall es) ∨ walkArms σ x j arms = .stuck
  | [], _, _ => Or.inr rfl
  | a :: as, j, h => by
      simp only [Stmt.noRetArms, Bool.and_eq_true] at h
      unfold walkArms
      split_ifs
      · exact walk_noRetC a h.1
      · exact walkArms_noRetC x as (j + 1) h.2
end

/-- **A block's atoms are on a path through it.** -/
theorem atom_on_pathC {a : Core.Atom} : ∀ {l : List Stmt} {es : List Ev}, walk σ l = .fall es →
    Stmt.atom a ∈ l → Ev.atom a ∈ es
  | [], _, _, hm => (List.not_mem_nil hm).elim
  | s :: l, es, hw, hm => by
      rw [walk] at hw
      rcases ho : walk1 σ s with es1 | ⟨es1, vs1⟩ | _
      · rw [ho] at hw
        rcases hl : walk σ l with es2 | ⟨es2, vs2⟩ | _
        · rw [hl] at hw
          simp only [Out.seq, Out.pre, Out.fall.injEq] at hw
          subst hw
          rcases List.mem_cons.mp hm with rfl | hm
          · simp only [walk1, Out.fall.injEq] at ho
            subst ho
            exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_right _ (atom_on_pathC hl hm)
        · rw [hl] at hw; simp [Out.seq, Out.pre] at hw
        · rw [hl] at hw; simp [Out.seq, Out.pre] at hw
      · rw [ho] at hw; simp [Out.seq] at hw
      · rw [ho] at hw; simp [Out.seq] at hw

theorem lastOkC_split : ∀ {ss : List Stmt}, lastOkC ss = true →
    ∃ A vs, ss = A ⧺ [.ret vs] ∧ Stmt.noRetList A = true
  | [], h => by simp [lastOkC] at h
  | [.ret vs], _ => ⟨[], vs, rfl, rfl⟩
  | s :: s' :: ss, h => by
    have h' : Stmt.noRet s = true ∧ lastOkC (s' :: ss) = true := by
      cases s <;> simp_all [lastOkC]
    obtain ⟨A, vs, he, hA⟩ := lastOkC_split h'.2
    refine ⟨s :: A, vs, by rw [he]; rfl, ?_⟩
    simp only [Stmt.noRetList, h'.1, hA, Bool.and_self]
  | [.atom _], h => by simp [lastOkC] at h
  | [.ite ..], h => by simp [lastOkC] at h
  | [.match_ ..], h => by simp [lastOkC] at h
  | [.call ..], h => by simp [lastOkC] at h
  | [.callIf ..], h => by simp [lastOkC] at h
  | [.dispatch ..], h => by simp [lastOkC] at h

/-- On a path through the last window's statements, which return, every atom before the `ret`
is an event. -/
theorem atoms_last {ss : List Stmt} (h : lastOkC ss = true) {o : Out} (hw : walk σ ss = o)
    (hs : o ≠ .stuck) {a : Core.Atom} (ha : Stmt.atom a ∈ ss) : Ev.atom a ∈ o.evs := by
  obtain ⟨A, vs, rfl, hA⟩ := lastOkC_split h
  rw [walk_appendC] at hw
  rcases walk_noRetC A hA with ⟨eA, h1⟩ | h1
  · rw [h1] at hw
    subst hw
    simp only [walk, walk1, Out.seq, Out.pre, Out.evs, List.append_nil]
    rcases List.mem_append.mp ha with ha | ha
    · exact atom_on_pathC h1 ha
    · simp at ha
  · rw [h1] at hw
    exact absurd hw.symm (by simpa [Out.seq] using hs)

end Walk

/-! ## Statements without `ret` -/

theorem noRetList_append : ∀ (A B : List Stmt),
    Stmt.noRetList (A ++ B) = (Stmt.noRetList A && Stmt.noRetList B)
  | [], _ => by simp [Stmt.noRetList]
  | a :: A, B => by simp only [List.cons_append, Stmt.noRetList, noRetList_append A B, Bool.and_assoc]

/-- **A loop helper's tail call's arguments**, on a body that returns only at its end. -/
theorem tailArgs_of_lastOkC {fn : Core.Fn} (h : lastOkC fn.body = true) : tailArgs fn = tailArgsL fn := by
  obtain ⟨A, vs, hb, hA⟩ := lastOkC_split h
  have hr : fn.body.reverse = .ret vs :: A.reverse := by
    rw [hb]
    exact List.reverse_append ..
  unfold tailArgs tailArgsL
  rw [hr]
  rcases vs with _ | _
  · rcases hA' : A.reverse with _ | ⟨s, rpre⟩
    · rfl
    · cases s with
      | callIf c g args =>
        have e : A = rpre.reverse ++ [.callIf c g args] := by
          rw [← List.reverse_reverse A, hA', List.reverse_cons]
        rw [e, noRetList_append, Bool.and_eq_true] at hA
        simp only [hA.1, Bool.and_true]
      | _ => rfl
  · rfl

theorem lastOkC_append : ∀ (A : List Stmt) {B : List Stmt}, Stmt.noRetList A = true →
    lastOkC B = true → lastOkC (A ++ B) = true
  | [], _, _, hB => hB
  | a :: A, B, hA, hB => by
    simp only [Stmt.noRetList, Bool.and_eq_true] at hA
    have ih := lastOkC_append A hA.2 hB
    cases h : A ++ B with
    | nil => rw [h] at ih; simp [lastOkC] at ih
    | cons x xs =>
      rw [List.cons_append, h]
      rw [h] at ih
      cases a <;> simp_all [lastOkC, Stmt.noRet]

/-! ## A loop helper's last call -/

theorem loop_split {fn : Core.Fn} (h : fn.loop = true) :
    ∃ A c args, fn.body = A ⧺ [.callIf c fn.name args, .ret []] := by
  unfold Core.Fn.loop at h
  split at h
  · rename_i c g args rest hr
    refine ⟨rest.reverse, c, args, ?_⟩
    rw [← List.reverse_reverse fn.body, hr, ← beq_iff_eq.mp h]
    simp
  · cases h

/-- A conditional call's event, `.skip` or `.call` as its condition says. -/
theorem callIf_ev {σ : Val} (c : V) (f : String) (args : List V) :
    Ev.call? (if σ c = 0 then Ev.skip f args else Ev.call f args []) =
      some ⟨f, args, [], !(decide (σ c = 0))⟩ := by
  split_ifs with h <;> simp [Ev.call?, h]

/-- On a path through a loop helper returning only at its end, its last call is its closing one. -/
theorem lastCall_of {fn : Core.Fn} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hl : fn.loop = true) (hok : lastOkC fn.body = true) :
    ∀ c, (calls es).getLast? = some c → c.f = fn.name := by
  obtain ⟨A, c, args, hb⟩ := loop_split hl
  obtain ⟨A', vs', hb', hA'⟩ := lastOkC_split hok
  rw [hb, show A ++ [Stmt.callIf c fn.name args, .ret []] =
    (A ⧺ [.callIf c fn.name args]) ⧺ [.ret []] by simp] at hb'
  obtain ⟨rfl, -⟩ := List.append_inj' hb' rfl
  rw [noRetList_append] at hA'
  rw [hb, walk_appendC] at hw
  rcases walk_noRetC A ((Bool.and_eq_true _ _).mp hA').1 with ⟨eA, h1⟩ | h1
  · have hw2 : walk σ [Stmt.callIf c fn.name args, .ret []] =
        .ret [Ev.inK c, if σ c = 0 then Ev.skip fn.name args else Ev.call fn.name args []] [] := rfl
    rw [h1, hw2] at hw
    simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    intro c' hc'
    simp [calls, List.filterMap_append, callIf_ev] at hc'
    rw [← hc']
  · rw [h1] at hw
    cases hw

end
end LeanVM.Guest.B2C
