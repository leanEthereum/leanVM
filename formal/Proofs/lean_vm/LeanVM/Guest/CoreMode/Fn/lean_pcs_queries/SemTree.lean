/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.SemTree

  The semantic contracts' obligations (`CoreMode.SemF`) of `lean_pcs_tree`, the caller of `lean_pcs_queries`.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs
public import LeanVM.Guest.B1.LeanPcs.Tree
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.B1.Common.PopsSeg
import LeanVM.Core.Memory.Straight
import LeanVM.Core.Value.Bits

/-!
# `lean_pcs_tree`, a caller of `lean_pcs_queries`

`lean_pcs_tree` (`ptBody`) writes what its level's rows fold by, has its cap hinted and checked, and enters the
`lean_pcs_queries` its windows' selector names. Its contract (`leanPcsTreeSem`) asks at entry the windows'
cells of the level's queries, for the window count its selector names, and gives nothing at return:
the folds its queries leave are a run of its static contract. Its callee `lean_pcs_queries` of `w`
windows asks those cells (`pqSem w`), and the one entered is at the selector's index
(`call_idx_walk`), so its entry set is `lean_pcs_tree`'s own. `lean_pcs_cap_hints` has no contract.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-- **`lean_pcs_tree` before its return is atoms and two dispatches.** -/
theorem ptPre_flatC (base folds : ℕ) : FlatC (ptPre base folds) := fun s hs ↦ by
  rcases ptPre_mem hs with rfl | rfl | h
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · exact .inl h

/-- **A call event of a flat block** is a top-level call's, or a dispatch's on its callee at the
index whose power of `g` is the selector's word. -/
theorem call_idx_walk {g : FnId} {args rets : List V} :
    ∀ {ss : List Stmt} {es : List Ev}, FlatC ss →
    walk σ ss = .fall es → Ev.call g args rets ∈ es →
      Stmt.call g args rets ∈ ss ∨ ∃ x fs a, ∃ h :
          a < fs.length, Stmt.dispatch x fs args rets ∈ ss ∧
        σ x = ofK (addressOfIndex a) ∧ g = fs[a]
  | [], _, _, h, he => by simp only [walk, Out.fall.injEq] at h; subst h; simp at he
  | s :: ss, es, hF, h, he => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_append.mp he with he | he
    · have hs : FlatC [s] :=
        fun t ht ↦ hF t (by rw [List.mem_singleton.mp ht]; exact List.mem_cons_self)
      have hw : walk σ [s] = .fall e1 := by simp only [walk, h1, Out.seq, Out.pre, List.append_nil]
      rcases call_mem_walk hs hw he with hc | ⟨x, fs, hd, -⟩
      · exact .inl (List.mem_cons.mpr (.inl (List.mem_singleton.mp hc)))
      · obtain rfl := List.mem_singleton.mp hd
        obtain ⟨a, ha, hx, rfl⟩ := Memory.pick_fall fs 0 h1
        rw [List.mem_singleton, Ev.call.injEq] at he
        exact .inr ⟨x, fs, a, ha, List.mem_cons_self, by rw [hx, Nat.zero_add], he.1⟩
    · rcases call_idx_walk (flatC_cons hF) h2 he with h | ⟨x, fs, a, ha, h, hx, hg⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨x, fs, a, ha, List.mem_cons_of_mem _ h, hx, hg⟩

/-- **`lean_pcs_tree`'s obligations**: for core data whose body is the template, whose contract is
`leanPcsTreeSem`, its `lean_pcs_cap_hints` callees without one, its `lean_pcs_queries` callee of `a + 1` windows
with `pqSem (a + 1)`, with no run exempt. The `lean_pcs_queries` it enters is the one at its windows
selector's index, so that callee's entry set, the windows' cells of the level's queries, is
`lean_pcs_tree`'s own. -/
theorem leanPcsTree_semF {rd : Reader} {base folds : ℕ} {Cf : CFun} {σ : Val}
    (hbody : Cf.fn.body = ptBody base folds) (hpar : Cf.fn.params = (List.range 6).map V.n)
    (hsm : Cf.sm Cf.fn.id = some leanPcsTreeSem) (hsc : ∀ g ∈ capHintsFns, Cf.sm g = none)
    (hsq : ∀ a (h : a < (leanPcsQueriesFns base).length), Cf.sm (leanPcsQueriesFns base)[a] =
        some (pqSem (a + 1)))
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hFC := ptPre_flatC base folds
  have hlen : (leanPcsQueriesFns base).length = 4 := by cases base <;> rfl
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by
    rw [hpar]; rfl
  -- a returning path: the statements before the return, then the return of the root's three cells
  have hwalk : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → walk σ (ptPre base folds) = .fall es ∧
      vs.length = 3 :=
    fun {es vs} hwk ↦ by
      rw [hbody, ptBody] at hwk
      obtain ⟨esA, esB, hA, hB, rfl⟩ := walk_flatC_ret hFC hwk
      have hr := walk_straight σ (ptRets (ptC base folds).2.2) [] rfl
      rw [List.nil_append] at hr
      rw [hr, Out.ret.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      rw [List.flatMap_nil, List.append_nil]
      exact ⟨hA, rfl⟩
  -- a call event: `lean_pcs_cap_hints`', or that of the `lean_pcs_queries` at the windows selector's index
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      (g ∈ capHintsFns ∧ rets.length = 3) ∨ ∃ a, ∃ h : a < (leanPcsQueriesFns base).length,
        σ (.n 5) = ofK (addressOfIndex a) ∧ g = (leanPcsQueriesFns base)[a] ∧
        args = [.n (ptCap base folds + 1), .n (ptCap base folds + 2), .n (ptC base folds).2.1,
            .n 0, .n 2, .n 3] ∧
        rets = [.n (ptC base folds).2.2] :=
    fun {es vs g args rets} hwk he ↦ by
      rcases call_idx_walk hFC (hwalk hwk).1 he with h | ⟨x, fs, a, ha, h, hx, hg⟩
      · rcases ptPre_mem h with h | h | ⟨a, h⟩ <;> cases h
      · rcases ptPre_mem h with h | h | ⟨b, h⟩
        · rw [Stmt.dispatch.injEq] at h
          obtain ⟨-, rfl, -, rfl⟩ := h
          exact .inl ⟨by rw [hg]; exact List.getElem_mem ha, rfl⟩
        · rw [Stmt.dispatch.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact .inr ⟨a, ha, hx, hg, rfl, rfl⟩
        · cases h
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk _ ↦ ?_
      ret := fun es vs S _ hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hpar]; rfl, fun es vs hwk ↦ by rw [(hwalk hwk).2]; rfl⟩
  · -- a call: `lean_pcs_cap_hints` has no contract; the entry set of the `lean_pcs_queries` of `a + 1`
    -- windows is its own, the windows selector `g^a`
    rcases hcall hwk (List.mem_append_right _ List.mem_cons_self) with ⟨hg, -⟩ |
        ⟨a, ha, hx, rfl, rfl, rfl⟩
    · rw [hsc g hg] at hS
      cases hS
    · rw [hsq a ha, Option.some.injEq] at hS
      subst hS
      refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ⟨_, hsm, ?_⟩)⟩
      obtain ⟨n, hn, hng, hq⟩ := hy
      rw [hlen] at ha
      refine ⟨a + 1, n, by omega, by omega, hn, ?_, ?_, ?_⟩
      · rw [hps, Nat.add_sub_cancel, Value.gen_pow_eq_ofK]
        exact hx
      · rw [hps]
        exact hng
      · rw [hps]
        exact hq
  · -- it does not call itself: its calls return words
    rcases hcall hwk (List.mem_append_right _ List.mem_cons_self) with ⟨-, hr⟩ |
        ⟨a, ha, -, -, -, hr⟩
    · cases hr
    · cases hr
  · -- nothing at return
    rw [hsm, Option.some.injEq] at hS
    subst hS
    exact hy.elim

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_queries
