/-
  LeanVM.Compiler.ModedPass

  How the modedness check passes core atoms (`drain`, `fill`, `seek`): the cells it says written
  stay, the atoms passed are entered in order, their hints queued, and every atom left behind is
  done (`finish`'s names and slot checks on those cells).
-/

module

public import LeanVM.Compiler.ModedSound

/-!
# Passing atoms

`drain`, `fill` and `seek` enter core atoms one after another, each time finishing the atom the
walk was at. None of them changes the cells the check says written (`MSt.S`, `MSt.H`,
`MSt.ones`): a pass from `st` over the atoms `as` (`Pass`) leaves `st` with the walk at the last
of them (or at none, once that is finished too), their core hints and `HeapBuf`s queued, and every
atom it left behind done on `st`'s cells (`FinOk`).
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- The core hint an atom queues to fire. -/
def qOf : Atom → List Core.Hint
  | .hint h => if isHeapBufB h then [] else [h]
  | _ => []

/-- The `HeapBuf` an atom queues to pair. -/
def cOf : Atom → List Core.Hint
  | .hint h => if isHeapBufB h then [h] else []
  | _ => []

theorem queued_eq (hq : List Core.Hint) (a : Atom) : queued hq a = hq ++ qOf a := by
  cases a <;> simp only [queued, qOf, List.append_nil]
  split <;> simp

theorem queuedBuf_eq (cq : List Core.Hint) (a : Atom) : queuedBuf cq a = cq ++ cOf a := by
  cases a <;> simp only [queuedBuf, cOf, List.append_nil]
  split <;> simp

theorem qOf_length (a : Atom) : (qOf a).length ≤ 1 := by
  cases a <;> simp only [qOf, List.length_nil, Nat.zero_le]
  split <;> simp

/-- **What finishing the atom `x` checks** on the cells of `st`: its values' cells written, a
load's slot written; nothing for a hint. -/
def FinOk (cx : MCx) (st : MSt) : Atom → Prop
  | .hint _ => True
  | .load d p off => namesIn cx st (atomNames (.load d p off)) = true ∧
      (slotOf cx p off).any (fun x => st.hasH x.1 x.2) = true
  | a => namesIn cx st (atomNames a) = true

theorem namesIn_congr {cx : MCx} {st st' : MSt} (hS : st'.S = st.S) (vs : List V) :
    namesIn cx st' vs = namesIn cx st vs := by
  simp only [namesIn, MSt.has, hS]

theorem FinOk.congr {cx : MCx} {st st' : MSt} (hS : st'.S = st.S) (hH : st'.H = st.H) {x : Atom} :
    FinOk cx st' x ↔ FinOk cx st x := by
  cases x <;> simp only [FinOk, namesIn_congr hS, MSt.hasH, hH]

theorem MSt.with_cur_self {st : MSt} {c : Option Atom} (h : st.cur = c) : { st with cur := c } = st := by
  cases st; simp_all

/-- `finish` sets the walk at no atom, the atom it was at done. -/
theorem finish_eq {cx : MCx} {st st' : MSt} (h : finish cx st = some st') :
    st' = { st with cur := none } ∧ ∀ x, st.cur = some x → FinOk cx st x := by
  unfold finish at h
  cases hc : st.cur with
  | none =>
      simp only [hc] at h
      cases h
      exact ⟨(MSt.with_cur_self hc).symm, fun x hx => by cases hx⟩
  | some x =>
      simp only [hc] at h
      have key : st' = { st with cur := none } ∧ FinOk cx st x := by
        cases x with
        | hint _ => cases h; exact ⟨rfl, trivial⟩
        | load d p off =>
            obtain ⟨hb, rfl⟩ := need_some h
            exact ⟨rfl, by simpa only [FinOk, Bool.and_eq_true] using hb⟩
        | _ => obtain ⟨hb, rfl⟩ := need_some h; exact ⟨rfl, hb⟩
      exact ⟨key.1, fun y hy => by cases hy; exact key.2⟩

/-- **A pass** from `st` over the atoms `as` to `st1`; `fl`: the last atom finished too. -/
structure Pass (cx : MCx) (st st1 : MSt) (as : List Atom) (fl : Bool) : Prop where
  eq : st1 = { st with
        cur := (if fl then none else (st.cur.toList ++ as).getLast?)
        hq := st.hq ++ as.flatMap qOf
        cq := st.cq ++ as.flatMap cOf }
  done : ∀ x ∈ (if fl then st.cur.toList ++ as else (st.cur.toList ++ as).dropLast), FinOk cx st x

theorem mem_dropLast_or {α : Type} {x : α} : ∀ {l : List α}, x ∈ l →
    x ∈ l.dropLast ∨ l.getLast? = some x
  | [], h => by simp at h
  | [a], h => by simp at h; subst h; simp
  | a :: b :: t, h => by
      rw [List.dropLast_cons_cons, List.getLast?_cons_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (by simp)
      · rcases mem_dropLast_or h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

namespace Pass

variable {cx : MCx} {st st1 st2 : MSt} {as : List Atom} {fl : Bool}

theorem nil (st : MSt) : Pass cx st st [] false where
  eq := by
    obtain ⟨S, H, ones, aS, aH, aO, hq, cur, bq, res, cq, sets⟩ := st
    cases cur <;> simp
  done := by intro x hx; cases h : st.cur <;> simp_all

theorem S (h : Pass cx st st1 as fl) : st1.S = st.S := by rw [h.eq]
theorem H (h : Pass cx st st1 as fl) : st1.H = st.H := by rw [h.eq]
theorem ones (h : Pass cx st st1 as fl) : st1.ones = st.ones := by rw [h.eq]
theorem sets (h : Pass cx st st1 as fl) : st1.sets = st.sets := by rw [h.eq]
theorem bq (h : Pass cx st st1 as fl) : st1.bq = st.bq := by rw [h.eq]
theorem res (h : Pass cx st st1 as fl) : st1.res = st.res := by rw [h.eq]
theorem hq (h : Pass cx st st1 as fl) : st1.hq = st.hq ++ as.flatMap qOf := by rw [h.eq]
theorem cq (h : Pass cx st st1 as fl) : st1.cq = st.cq ++ as.flatMap cOf := by rw [h.eq]

theorem cur (h : Pass cx st st1 as false) : st1.cur = (st.cur.toList ++ as).getLast? := by
  rw [h.eq]; rfl

/-- One more atom entered. -/
theorem enter (h : Pass cx st st1 as false) (hf : finish cx st1 = some st2) (a : Atom) :
    Pass cx st (LeanVM.Compiler.enter st2 a) (as ++ [a]) false where
  eq := by
    obtain ⟨rfl, -⟩ := finish_eq hf
    rw [h.eq]
    simp [LeanVM.Compiler.enter, queued_eq, queuedBuf_eq]
  done := by
    obtain ⟨-, hfin⟩ := finish_eq hf
    intro x hx
    have hx2 : x ∈ st.cur.toList ++ as := by
      simpa only [Bool.false_eq_true, ↓reduceIte, ← List.append_assoc,
        List.dropLast_concat] using hx
    rcases mem_dropLast_or hx2 with h1 | h1
    · exact h.done x (by simpa using h1)
    · exact (FinOk.congr h.S h.H).mp (hfin x (by rw [h.cur]; exact h1))

/-- The last atom finished. -/
theorem finish (h : Pass cx st st1 as false) (hf : finish cx st1 = some st2) :
    Pass cx st st2 as true where
  eq := by
    obtain ⟨rfl, -⟩ := finish_eq hf
    rw [h.eq]
    simp
  done := by
    obtain ⟨-, hfin⟩ := finish_eq hf
    intro x hx
    simp only [↓reduceIte] at hx
    rcases mem_dropLast_or hx with h1 | h1
    · exact h.done x (by simpa using h1)
    · exact (FinOk.congr h.S h.H).mp (hfin x (by rw [h.cur]; exact h1))

end Pass

/-! ## `drain`, `fill`, `seek` -/

theorem drain_pass' {cx : MCx} {st0 : MSt} {as0 : List Atom} :
    ∀ (cs : List Stmt) {st st1 : MSt} {cs1 : List Stmt}, Pass cx st0 st as0 false →
      drain cx st cs = some (st1, cs1) →
      ∃ as, cs = as.map Stmt.atom ++ cs1 ∧ Pass cx st0 st1 (as0 ++ as) true
  | [], st, st1, cs1, hp, h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st', hf, rfl, rfl⟩ := h
      exact ⟨[], by simp, by simpa using hp.finish hf⟩
  | s :: cs, st, st1, cs1, hp, h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · next st' hf =>
              obtain ⟨as, hcs, hp'⟩ := drain_pass' cs (hp.enter hf a) h
              subst hcs
              exact ⟨a :: as, by simp, by simpa using hp'⟩
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st', hf, rfl, rfl⟩ := h
          exact ⟨[], by simp, by simpa using hp.finish hf⟩

/-- **`drain` passes the leading atoms**, the last finished. -/
theorem drain_pass {cx : MCx} {st st1 : MSt} {cs cs1 : List Stmt} (h : drain cx st cs = some (st1, cs1)) :
    ∃ as, cs = as.map Stmt.atom ++ cs1 ∧ Pass cx st st1 as true := by
  simpa using drain_pass' cs (Pass.nil st) h

theorem fill_pass' {cx : MCx} {k : ℕ} {st0 : MSt} {as0 : List Atom} :
    ∀ (cs : List Stmt) {st st1 : MSt} {cs1 : List Stmt}, Pass cx st0 st as0 false →
      fill cx k st cs = some (st1, cs1) →
      ∃ as, cs = as.map Stmt.atom ++ cs1 ∧ Pass cx st0 st1 (as0 ++ as) false ∧
        (st.hq.length ≤ k → st1.hq.length = k)
  | cs, st, st1, cs1, hp, h => by
      unfold fill at h
      split at h
      · next hk =>
          cases h
          exact ⟨[], by simp, by simpa using hp, fun h' => by omega⟩
      · next hk =>
          match cs, h with
          | .atom a :: cs, h =>
              simp only at h
              split at h
              · next st' hf =>
                  obtain ⟨as, hcs, hp', hl⟩ := fill_pass' cs (hp.enter hf a) h
                  subst hcs
                  refine ⟨a :: as, by simp, by simpa using hp', fun h' => hl ?_⟩
                  obtain ⟨rfl, -⟩ := finish_eq hf
                  simp only [LeanVM.Compiler.enter, queued_eq, List.length_append]
                  have := qOf_length a
                  omega
              · cases h

/-- **`fill` passes atoms** until `k` core hints are queued, exactly `k` from fewer. -/
theorem fill_pass {cx : MCx} {k : ℕ} {st st1 : MSt} {cs cs1 : List Stmt}
    (h : fill cx k st cs = some (st1, cs1)) :
    ∃ as, cs = as.map Stmt.atom ++ cs1 ∧ Pass cx st st1 as false ∧
      (st.hq.length ≤ k → st1.hq.length = k) := by
  simpa using fill_pass' cs (Pass.nil st) h

theorem seekNext_pass' {cx : MCx} {p : Atom → Bool} {st0 : MSt} {as0 : List Atom} :
    ∀ (cs : List Stmt) {st st1 : MSt} {cs1 : List Stmt}, Pass cx st0 st as0 false →
      seekNext cx p st cs = some (st1, cs1) →
      ∃ as x, cs = (as ++ [x]).map Stmt.atom ++ cs1 ∧ p x = true ∧
        Pass cx st0 st1 (as0 ++ as ++ [x]) false ∧ st1.cur = some x
  | [], st, st1, cs1, _, h => by simp [seekNext] at h
  | s :: cs, st, st1, cs1, hp, h => by
      cases s with
      | atom a =>
          simp only [seekNext] at h
          split at h
          · next st' hf =>
              split at h
              · next hpa =>
                  cases h
                  exact ⟨[], a, by simp, hpa, by simpa using hp.enter hf a, rfl⟩
              · obtain ⟨as, x, hcs, hx, hp', hc⟩ := seekNext_pass' cs (hp.enter hf a) h
                subst hcs
                exact ⟨a :: as, x, by simp, hx, by simpa using hp', hc⟩
          · cases h
      | _ => simp [seekNext] at h

/-- **`seek` finds the atom** an instruction is of: the walk's, or after passing atoms. -/
theorem seek_pass {cx : MCx} {p : Atom → Bool} {st st1 : MSt} {cs cs1 : List Stmt}
    (h : seek cx p st cs = some (st1, cs1)) :
    ∃ as x, cs = as.map Stmt.atom ++ cs1 ∧ p x = true ∧ Pass cx st st1 as false ∧ st1.cur = some x := by
  unfold seek at h
  split at h
  · next hc =>
      cases h
      rw [Option.any_eq_true] at hc
      obtain ⟨x, hx, hpx⟩ := hc
      exact ⟨[], x, by simp, hpx, Pass.nil st, hx⟩
  · obtain ⟨as, x, hcs, hx, hp, hc⟩ := seekNext_pass' cs (Pass.nil st) h
    subst hcs
    exact ⟨as ++ [x], x, by simp, hx, by simpa using hp, hc⟩

end
end LeanVM.Compiler
