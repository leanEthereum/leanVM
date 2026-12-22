/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.SemTree

  The semantic contracts' obligations (`CoreMode.SemF`) of `pcs_tree`, the caller of `pcs_queries`.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.Tree
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend

/-!
# `pcs_tree`, a caller of `pcs_queries`

`pcs_tree` (`ptBody`) builds the eq table, has its cap hinted and checked, and enters the `pcs_queries` its windows'
selector names. It has no semantic contract, and the folds its queries leave are a run of its static contract. Its
callee `pcs_queries` has one (`pqSem`), so its obligations are proved here: `pcs_cap_hints` has no contract, and
`pcs_queries`' asks nothing at entry.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-- `pcs_tree`'s statements before its return. -/
def ptBlock (base folds : ℕ) : List Stmt :=
  ptHead (ptEqsG folds) ⧺ eqtreeT (.n 1) (.n 7) 0 16 folds ⧺
    (ptTail (ptCap folds) (word (2 ^ (2 ^ folds - 2)) 0) (pcsQueriesFns base)).dropLast

/-- **`pcs_tree`'s body** is its block, then the return of the root's three cells. -/
theorem ptBody_eq (base folds : ℕ) : ptBody base folds =
    ptBlock base folds ⧺ [.ret [.n (ptCap folds + 6), .n (ptCap folds + 7), .n (ptCap folds + 8)]] := by
  simp [ptBody, ptBlock, ptTail]

/-- A statement of the block's last part: one of its two dispatches, or an atom. -/
theorem ptTail_mem {k : ℕ} {eqwG : E} {queries : List FnId} {s : Stmt}
    (h : s ∈ (ptTail k eqwG queries).dropLast) :
    s = .dispatch (.n 4) capHintsFns [] [.n k, .n (k + 1), .n (k + 2)] ∨
      s = .dispatch (.n 5) queries [.n (k + 1), .n (k + 2), .n (k + 4), .n 0, .n 2, .n 3] [.n (k + 5)] ∨
      ∃ a, s = .atom a := by
  simp only [ptTail, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

/-- A statement of the block: one of its two dispatches, or an atom. -/
theorem ptBlock_mem {base folds : ℕ} {s : Stmt} (h : s ∈ ptBlock base folds) :
    s = .dispatch (.n 4) capHintsFns [] [.n (ptCap folds), .n (ptCap folds + 1), .n (ptCap folds + 2)] ∨
      s = .dispatch (.n 5) (pcsQueriesFns base)
        [.n (ptCap folds + 1), .n (ptCap folds + 2), .n (ptCap folds + 4), .n 0, .n 2, .n 3] [.n (ptCap folds + 5)] ∨
      ∃ a, s = .atom a := by
  unfold ptBlock at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inr (.inr (ptHead_atoms _ s h))
  · exact .inr (.inr (eqtreeT_atoms _ _ _ _ _ s h))
  · exact ptTail_mem h

/-- **The block is atoms and two dispatches.** -/
theorem ptBlock_flatC (base folds : ℕ) : FlatC (ptBlock base folds) := fun s hs ↦ by
  rcases ptBlock_mem hs with rfl | rfl | h
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · exact .inl h

/-- **`pcs_tree`'s obligations**: for core data whose body is the template, with no contract of its own, its
`pcs_cap_hints` callees without one, its `pcs_queries` callees' `pqSem`, with no run exempt. -/
theorem pcsTree_semF {rd : Reader} {base folds : ℕ} {Cf : CFun} {σ : Val}
    (hbody : Cf.fn.body = ptBody base folds) (hsm : Cf.sm Cf.fn.id = none)
    (hsc : ∀ g ∈ capHintsFns, Cf.sm g = none) (hsq : ∀ g ∈ pcsQueriesFns base, Cf.sm g = some pqSem)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hFC := ptBlock_flatC base folds
  -- a call event of a returning path is a dispatch's: `pcs_cap_hints`' or `pcs_queries`'
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      g ∈ capHintsFns ∨ (g ∈ pcsQueriesFns base ∧ args.length = 6 ∧ rets.length = 1) :=
    fun {es vs g args rets} hwk he ↦ by
      rw [hbody, ptBody_eq] at hwk
      obtain ⟨esA, esB, hA, hB, rfl⟩ := walk_flatC_ret hFC hwk
      have hr := walk_straight σ [.n (ptCap folds + 6), .n (ptCap folds + 7), .n (ptCap folds + 8)] [] rfl
      rw [List.nil_append] at hr
      rw [hr, Out.ret.injEq] at hB
      obtain ⟨rfl, -⟩ := hB
      rw [List.flatMap_nil, List.append_nil] at he
      rcases call_mem_walk hFC hA he with h | ⟨x, fs, h, hg⟩
      · rcases ptBlock_mem h with h | h | ⟨a, h⟩ <;> cases h
      · rcases ptBlock_mem h with h | h | ⟨a, h⟩
        · rw [Stmt.dispatch.injEq] at h
          obtain ⟨-, rfl, -, -⟩ := h
          exact .inl hg
        · rw [Stmt.dispatch.injEq] at h
          obtain ⟨-, rfl, rfl, rfl⟩ := h
          exact .inr ⟨hg, rfl, rfl⟩
        · cases h
  refine
    { own := fun S hS ↦ (by rw [hsm] at hS; cases hS)
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S _ hS ↦ (by rw [hsm] at hS; cases hS)
      ret := fun es vs S _ hS ↦ (by rw [hsm] at hS; cases hS)
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  -- a call: `pcs_cap_hints` has no contract, `pcs_queries`' needs nothing
  rcases hcall hwk (List.mem_append_right _ List.mem_cons_self) with hg | ⟨hg, ha, hr⟩
  · rw [hsc g hg] at hS
    cases hS
  · rw [hsq g hg, Option.some.injEq] at hS
    subst hS
    exact ⟨ha.symm, hr.symm, fun y hy ↦ False.elim hy⟩

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
