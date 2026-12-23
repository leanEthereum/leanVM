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
import LeanVM.Guest.Value.Bits

/-!
# `pcs_tree`, a caller of `pcs_queries`

`pcs_tree` (`ptBody`) builds the eq table, has its cap hinted and checked, and enters the
`pcs_queries` its windows' selector names. Its contract (`pcsTreeSem`) asks at entry the windows'
cells of the level's queries, for the window count its selector names, and gives nothing at return:
the folds its queries leave are a run of its static contract. Its callee `pcs_queries` of `w`
windows asks those cells (`pqSem w`), and the one entered is at the selector's index
(`call_idx_walk`), so its entry set is `pcs_tree`'s own. `pcs_cap_hints` has no contract.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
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
    ptBlock base folds ⧺
    [.ret [.n (ptCap folds + 6), .n (ptCap folds + 7), .n (ptCap folds + 8)]] := by
  simp [ptBody, ptBlock, ptTail]

/-- A statement of the block's last part: one of its two dispatches, or an atom. -/
theorem ptTail_mem {k : ℕ} {eqwG : E} {queries : List FnId} {s : Stmt}
    (h : s ∈ (ptTail k eqwG queries).dropLast) :
    s = .dispatch (.n 4) capHintsFns [] [.n k, .n (k + 1), .n (k + 2)] ∨
      s = .dispatch (.n 5) queries [.n (k + 1), .n (k + 2), .n (k + 4), .n 0, .n 2, .n 3]
          [.n (k + 5)] ∨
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
    s = .dispatch (.n 4) capHintsFns []
    [.n (ptCap folds), .n (ptCap folds + 1), .n (ptCap folds + 2)] ∨
      s = .dispatch (.n 5) (pcsQueriesFns base)
        [.n (ptCap folds + 1), .n (ptCap folds + 2), .n (ptCap folds + 4), .n 0, .n 2, .n 3]
            [.n (ptCap folds + 5)] ∨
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

/-- The callee a dispatch picks is at the index whose power of `g` is the selector's word. -/
private theorem pick_at {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ) {es : List Ev},
    pick σ x args rets j fs = .fall es →
      ∃ a, ∃ h : a < fs.length, σ x = ofK (addressOfIndex (j + a)) ∧ es = [.call fs[a] args rets]
  | [], _, _, h => by simp [pick] at h
  | f :: fs, j, es, h => by
    unfold pick at h
    split_ifs at h with hx
    · simp only [Out.fall.injEq] at h
      exact ⟨0, Nat.zero_lt_succ _, hx, h.symm⟩
    · obtain ⟨a, ha, hxa, rfl⟩ := pick_at fs (j + 1) h
      exact ⟨a + 1, Nat.succ_lt_succ ha, by rw [hxa, show j + 1 + a = j + (a + 1) by omega], rfl⟩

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
        obtain ⟨a, ha, hx, rfl⟩ := pick_at fs 0 h1
        rw [List.mem_singleton, Ev.call.injEq] at he
        exact .inr ⟨x, fs, a, ha, List.mem_cons_self, by rw [hx, Nat.zero_add], he.1⟩
    · rcases call_idx_walk (flatC_cons hF) h2 he with h | ⟨x, fs, a, ha, h, hx, hg⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨x, fs, a, ha, List.mem_cons_of_mem _ h, hx, hg⟩

/-- **`pcs_tree`'s obligations**: for core data whose body is the template, whose contract is
`pcsTreeSem`, its `pcs_cap_hints` callees without one, its `pcs_queries` callee of `a + 1` windows
with `pqSem (a + 1)`, with no run exempt. The `pcs_queries` it enters is the one at its windows
selector's index, so that callee's entry set, the windows' cells of the level's queries, is
`pcs_tree`'s own. -/
theorem pcsTree_semF {rd : Reader} {base folds : ℕ} {Cf : CFun} {σ : Val}
    (hbody : Cf.fn.body = ptBody base folds) (hpar : Cf.fn.params = (List.range 6).map V.n)
    (hsm : Cf.sm Cf.fn.id = some pcsTreeSem) (hsc : ∀ g ∈ capHintsFns, Cf.sm g = none)
    (hsq : ∀ a (h : a < (pcsQueriesFns base).length), Cf.sm (pcsQueriesFns base)[a] =
        some (pqSem (a + 1)))
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  have hFC := ptBlock_flatC base folds
  have hlen : (pcsQueriesFns base).length = 4 := by cases base <;> rfl
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] := by
    rw [hpar]; rfl
  -- a returning path: the block, then the return of the root's three cells
  have hwalk : ∀ {es vs}, walk σ Cf.fn.body = .ret es vs → walk σ (ptBlock base folds) = .fall es ∧
      vs.length = 3 :=
    fun {es vs} hwk ↦ by
      rw [hbody, ptBody_eq] at hwk
      obtain ⟨esA, esB, hA, hB, rfl⟩ := walk_flatC_ret hFC hwk
      have hr :=
          walk_straight σ [.n (ptCap folds + 6), .n (ptCap folds + 7), .n (ptCap folds + 8)] [] rfl
      rw [List.nil_append] at hr
      rw [hr, Out.ret.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      rw [List.flatMap_nil, List.append_nil]
      exact ⟨hA, rfl⟩
  -- a call event: `pcs_cap_hints`', or that of the `pcs_queries` at the windows selector's index
  have hcall : ∀ {es vs g args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
      (g ∈ capHintsFns ∧ rets.length = 3) ∨ ∃ a, ∃ h : a < (pcsQueriesFns base).length,
        σ (.n 5) = ofK (addressOfIndex a) ∧ g = (pcsQueriesFns base)[a] ∧
        args = [.n (ptCap folds + 1), .n (ptCap folds + 2), .n (ptCap folds + 4),
            .n 0, .n 2, .n 3] ∧
        rets = [.n (ptCap folds + 5)] :=
    fun {es vs g args rets} hwk he ↦ by
      rcases call_idx_walk hFC (hwalk hwk).1 he with h | ⟨x, fs, a, ha, h, hx, hg⟩
      · rcases ptBlock_mem h with h | h | ⟨a, h⟩ <;> cases h
      · rcases ptBlock_mem h with h | h | ⟨b, h⟩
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
  · -- a call: `pcs_cap_hints` has no contract; the entry set of the `pcs_queries` of `a + 1`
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

end LeanVM.Guest.CoreMode.Own.pcs_queries
