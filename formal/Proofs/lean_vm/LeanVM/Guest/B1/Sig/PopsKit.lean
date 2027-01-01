/-
  LeanVM.Guest.B1.Sig.PopsKit

  Pops of blocks beyond `FallPops`: they depend only on the values a block names, survive a renaming of its values,
  and a block setting up calls pops its own entries with its callees' spliced in (`SplicePops`).
-/

module

public import LeanVM.Guest.Pops
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Core.StmtsAppend
import Mathlib.Data.List.Basic

/-!
# Pops, generically

* `SplicePops`: a block falling through, its calls' entries `ks` spliced in; `SplicePops.append`, `SplicePops.call`;
* `retPops_of_fallPops`: a block returning after a block popping `ps` pops `ps`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1.Sig

@[expose] public section

variable {rd : Reader}

/-! ## Returning -/

/-- **A block returning after a block popping `ps`** pops `ps` and sets up no call. -/
theorem retPops_of_fallPops {σ : Val} {xs : List Stmt} {vs : List V} {ps : List Pop}
    (h : FallPops rd σ xs ps) :
    ∃ es, walk σ (xs ⧺ [.ret vs]) = .ret es vs ∧ calls es = [] ∧ evPops rd σ es = ps := by
  obtain ⟨es, hw, hc, rfl⟩ := h
  exact ⟨es, by rw [walk_append_fall _ hw]; simp [walk, walk1, Out.seq, Out.pre], hc, rfl⟩

/-! ## Calls -/

section Splice

variable {σ : Val}

/-- **A block falls through popping `ps`**, its calls' entries `ks` spliced in, one per call set up. -/
def SplicePops (rd : Reader) (σ : Val) (ss : List Stmt) (ks : List (List Pop)) (ps : List Pop) : Prop :=
  ∃ es, walk σ ss = .fall es ∧ (calls es).length = ks.length ∧ splice rd σ es ks = ps

theorem splice_append : ∀ (es es' : List Ev) (ks ks' : List (List Pop)), (calls es).length = ks.length →
    splice rd σ (es ++ es') (ks ++ ks') = splice rd σ es ks ++ splice rd σ es' ks'
  | [], _, ks, _, h => by
      have : ks = [] := List.eq_nil_of_length_eq_zero (by simpa [calls] using h.symm)
      subst this; rfl
  | .atom a :: es, es', ks, ks', h => by
      simp only [List.cons_append, splice, List.append_assoc]
      rw [splice_append es es' ks ks' (by simpa only [calls, List.filterMap_cons, Ev.call?, List.length_cons,
        Nat.add_right_cancel_iff] using h)]
  | .inK _ :: es, es', ks, ks', h => by
      simp only [List.cons_append, splice]
      exact splice_append es es' ks ks' (by simpa only [calls, List.filterMap_cons, Ev.call?, List.length_cons,
        Nat.add_right_cancel_iff] using h)
  | .call .. :: es, es', ks, ks', h => by
      obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
        rintro rfl; simp only [calls, List.filterMap_cons, Ev.call?, List.length_cons, List.length_nil] at h; omega)
      simp only [List.cons_append, splice, List.headD_cons, List.tail_cons, List.append_assoc]
      rw [splice_append es es' ks ks' (by simpa only [calls, List.filterMap_cons, Ev.call?, List.length_cons,
        Nat.add_right_cancel_iff] using h)]
  | .skip .. :: es, es', ks, ks', h => by
      obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
        rintro rfl; simp only [calls, List.filterMap_cons, Ev.call?, List.length_cons, List.length_nil] at h; omega)
      simp only [List.cons_append, splice, List.headD_cons, List.tail_cons, List.append_assoc]
      rw [splice_append es es' ks ks' (by simpa only [calls, List.filterMap_cons, Ev.call?, List.length_cons,
        Nat.add_right_cancel_iff] using h)]

theorem calls_append' (es es' : List Ev) : calls (es ++ es') = calls es ++ calls es' := List.filterMap_append

theorem splice_nil_of_calls (es : List Ev) (h : calls es = []) : splice rd σ es [] = evPops rd σ es := by
  have := splice_append_of_calls_nil (rd := rd) (σ := σ) (es := es) [] [] h
  simpa [splice] using this

theorem SplicePops.of_fallPops {ss : List Stmt} {ps : List Pop} (h : FallPops rd σ ss ps) :
    SplicePops rd σ ss [] ps := by
  obtain ⟨es, hw, hc, rfl⟩ := h
  exact ⟨es, hw, by rw [hc]; rfl, splice_nil_of_calls es hc⟩

theorem SplicePops.append {xs ys : List Stmt} {ks ks' : List (List Pop)} {p q : List Pop}
    (hx : SplicePops rd σ xs ks p) (hy : SplicePops rd σ ys ks' q) :
    SplicePops rd σ (xs ++ ys) (ks ++ ks') (p ++ q) := by
  obtain ⟨es, hw, hc, rfl⟩ := hx
  obtain ⟨es', hw', hc', rfl⟩ := hy
  exact ⟨es ++ es', by rw [walk_append_fall ys hw, hw', Out.pre],
    by rw [calls_append', List.length_append, List.length_append, hc, hc'], splice_append es es' ks ks' hc⟩

/-- **A call pops its callee's entries.** -/
theorem SplicePops.call (f : FnId) (args rets : List V) (k : List Pop) :
    SplicePops rd σ [.call f args rets] [k] k :=
  ⟨[.call f args rets], rfl, rfl, by simp [splice]⟩

theorem SplicePops.congr_pops {ss : List Stmt} {ks : List (List Pop)} {p q : List Pop}
    (h : SplicePops rd σ ss ks p) (e : p = q) : SplicePops rd σ ss ks q := e ▸ h

end Splice

/-! ## Streams -/

section Streams

/-- **Interleaved blocks of distinct streams** pop, stream by stream, all of the first, then all of the second. -/
theorem flatMap_split_filter {α : Type} (A B : α → List Pop) (hd : ∀ x y, ∀ p ∈ A x, ∀ q ∈ B y, p.1 ≠ q.1)
    (s : String) : ∀ l : List α,
    (l.flatMap fun x => A x ++ B x).filter (·.1 == s) = (l.flatMap A ++ l.flatMap B).filter (·.1 == s)
  | [] => rfl
  | x :: l => by
      have ih := flatMap_split_filter A B hd s l
      simp only [List.flatMap_cons, List.filter_append] at ih ⊢
      rw [ih]
      simp only [List.append_assoc]
      rw [← List.append_assoc ((B x).filter (·.1 == s)),
        filter_comm_of_disjoint (fun p hp q hq => by
          obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hq
          exact (hd y x q hy p hp).symm) s, List.append_assoc]

end Streams

end
end LeanVM.Guest.Memory
