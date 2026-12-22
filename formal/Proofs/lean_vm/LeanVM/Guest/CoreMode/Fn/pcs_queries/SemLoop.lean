/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.SemLoop

  The semantic contracts' obligations (`CoreMode.SemF`) of `pcs_queries`' loop.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.QueriesT
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.B1.Pcs.QueriesSound
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# `pcs_queries`' loop: the folds it writes

An iteration at `xi = g^i` of `N` (`pqLoopT`) needs at entry the cells of the records before its path's (`ChainCells`)
and guarantees at return the folds of the queries marked `g^k`, `i ≤ k < N` (`oqTop 1`). Given that such a query with
`k < i + 1` is the iteration's own (`hR`, from the level's marks, no two of them one):

* `call`: the dispatched `pcs_path` needs the loop's own entry set;
* `tail`: the next iteration's records are those before this one's, and this one's, `pcs_path`'s return set;
* `ret`: the iteration's own fold is written by the load of its query's record; a later one is in the tail call's
  return set, the call taken.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.Value LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-- **A loop's path**: its flat block, then its next call, taken or not, and its `ret []`. -/
theorem pqLoop_walk {A : List Stmt} (hA : FlatC A) {c : V} {name : FnId} {args : List V} {es : List Ev}
    {vs : List V} (h : walk σ (A ⧺ [.callIf c name args, .ret []]) = .ret es vs) :
    ∃ esA, walk σ A = .fall esA ∧ es = esA ++ slEvs σ (.callIf c name args) ∧ vs = [] := by
  obtain ⟨esA, esB, h1, h2, rfl⟩ := walk_flatC_ret hA h
  have hB : walk σ ([.callIf c name args] ++ [.ret []]) =
      .ret ([Stmt.callIf c name args].flatMap (slEvs σ)) [] :=
    walk_straight σ [] _ rfl
  have e : ([.callIf c name args, .ret []] : List Stmt) = [.callIf c name args] ++ [.ret []] := rfl
  rw [e, hB, Out.ret.injEq] at h2
  refine ⟨esA, h1, ?_, h2.2.symm⟩
  rw [← h2.1]
  simp

/-- **An iteration's calls**: its leaf's. -/
theorem pqLoopA_call {base w : ℕ} {g : FnId} {args rets : List V} (h : Stmt.call g args rets ∈ pqLoopA base w) :
    g = pqLeafName base := by
  unfold pqLoopA at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact absurd h (flat_no_call (flat_of_atoms (allAtoms_atoms [_, _, _, _])))
  · exact absurd h (flat_no_call (flat_of_atoms (oqSlotT_atoms _ _ _ _)))
  · simp only [List.mem_singleton, Stmt.call.injEq] at h
    exact h.1
  · exact absurd h (flat_no_call (flat_of_atoms (pqRecordA_atoms _)))
  · simp at h
  · exact absurd h (flat_no_call (flat_of_atoms (pqGuardA_atoms _)))

/-- **An iteration's dispatch**: its path's. -/
theorem pqLoopA_dispatch {base w : ℕ} {x : V} {fs : List FnId} {args rets : List V}
    (h : Stmt.dispatch x fs args rets ∈ pqLoopA base w) :
    fs = pqPathNames w ∧ args = pqPathArgs ∧ rets = [pqTied] := by
  unfold pqLoopA at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact absurd h (flat_no_dispatch (flat_of_atoms (allAtoms_atoms [_, _, _, _])))
  · exact absurd h (flat_no_dispatch (flat_of_atoms (oqSlotT_atoms _ _ _ _)))
  · simp at h
  · exact absurd h (flat_no_dispatch (flat_of_atoms (pqRecordA_atoms _)))
  · simp only [List.mem_singleton, Stmt.dispatch.injEq] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · exact absurd h (flat_no_dispatch (flat_of_atoms (pqGuardA_atoms _)))

/-- **The loop's obligations**, at a frame of iteration `i < N` of a level of `n` queries: for core data whose body is
the template, whose contract is `pqLoopSem w`, its paths' `pcsPathSem w`, its leaf without one; given that at `xi = g^i`
a query marked `g^k`, `i ≤ k`, has `i + 1 ≤ k` or is the iteration's own (`hR`). -/
theorem pqLoop_semF {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (_hrd : rd = L.read) (_hκ : κ ≤ 32)
    {base w : ℕ} {Cf : CFun} {σ : Val}
    (hbody : Cf.fn.body = pqLoopT base w Cf.fn.id) (hpar : Cf.fn.params = pqLoopParams)
    (hsm : Cf.sm Cf.fn.id = some (pqLoopSem w))
    (hsp : ∀ g ∈ pqPathNames w, Cf.sm g = some (pcsPathSem w))
    (hsl : Cf.sm (pqLeafName base) = none)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n : ℕ} (hn : n < 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ pqNLast = gen ^ (n - 1))
    (hR : ∀ i, σ pqXi = gen ^ i → ∀ j < n, ∀ k, i ≤ k →
      LoadHolds rd (σ pqQueries) (qMark + j) (gen ^ k) →
      i + 1 ≤ k ∨ σ pqQuery = σ pqQueries * gen ^ j) :
    SemF Cf rd σ := by
  have hb : Cf.fn.body = pqLoopA base w ⧺ [.callIf (.n (pqW + 11)) Cf.fn.id (pqNextArgs (pqW + 9)), .ret []] := hbody
  have hFC := pqLoopA_flatC base w
  have hps : Cf.fn.params.map σ = [σ pqXi, σ pqBound, σ pqLinks, σ pqQueries, σ pqNLast, σ pqEqw, σ pqTabs,
      σ pqCap, σ pqFlags] := by rw [hpar]; rfl
  -- the block's statements hold
  obtain ⟨es0, vs0, hw0⟩ := hpath
  obtain ⟨esA0, hA0, hes0, -⟩ := pqLoop_walk hFC (hb ▸ hw0)
  have hA : BlockOkC (fun _ _ _ ↦ True) rd σ (pqLoopA base w) :=
    blockOkC_of_walk hFC hA0 (fun e he ↦ hholds _ _ hw0 e (by rw [hes0]; exact List.mem_append_left _ he))
      fun _ _ _ ↦ trivial
  obtain ⟨hguard, hnext⟩ := pqGuard_hc (rd := rd) hpar hps hA (g := pqW + 9) fun a h ↦ pqLoopA_mem_guard h
  -- the path's record is a path's further in `links`
  have m0 : σ (.n pqT) = σ pqXi * σ pqXi := hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m1 : σ (.n (pqT + 1)) = σ (.n pqT) * σ (.n pqT) := hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m2 : σ (.n (pqT + 2)) = σ (.n (pqT + 1)) * σ (.n (pqT + 1)) :=
    hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have m3 : σ pqPrev = σ pqLinks * σ (.n (pqT + 2)) := hA.atom (a := .mul _ _ _) (by unfold pqLoopA; simp)
  have c6 : σ (.n (pqW + 6)) = word (2 ^ pcsRec) 0 :=
    hA.atom (a := .const _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have m7 : σ pqRec = σ pqPrev * σ (.n (pqW + 6)) :=
    hA.atom (a := .mul _ _ _) (pqLoopA_mem_record (by simp [pqRecordA]))
  have hrec : σ pqRec = σ pqLinks * (σ pqXi * gen) ^ pcsRec := by
    rw [m7, c6, word_two_pow (by decide), m3, m2, m1, m0, show pcsRec = 8 from rfl]
    ring
  have hdisp : Stmt.dispatch pqTie (pqPathNames w) pqPathArgs [pqTied] ∈ pqLoopA base w := by
    unfold pqLoopA; simp
  -- the loop is neither its leaf nor a path
  have hnl' : Cf.fn.id ≠ pqLeafName base := fun h ↦ by rw [h, hsl] at hsm; cases hsm
  have hnp : Cf.fn.id ∉ pqPathNames w := fun h ↦ by
    rw [hsp _ h, Option.some.injEq] at hsm
    exact absurd (congrArg SemC.np hsm) (by simp [pcsPathSem, pqLoopSem])
  -- a call event of the block is the leaf's or a path's
  have hcall : ∀ {esA f args rets}, walk σ (pqLoopA base w) = .fall esA → Ev.call f args rets ∈ esA →
      f = pqLeafName base ∨ f ∈ pqPathNames w ∧ args = pqPathArgs ∧ rets = [pqTied] := fun {esA f args rets} hA' he ↦ by
    rcases call_mem_walk hFC hA' he with h | ⟨x, fs, h, hf⟩
    · exact .inl (pqLoopA_call h)
    · obtain ⟨rfl, rfl, rfl⟩ := pqLoopA_dispatch h
      exact .inr ⟨hf, rfl, rfl⟩
  refine
    { own := fun S hS ↦ ?_
      call := fun t f _ hne pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    obtain ⟨-, -, -, rfl⟩ := pqLoop_walk hFC (hb ▸ hwk)
    rfl
  · -- a path's entry set is the loop's
    obtain ⟨esA, hA', hes, -⟩ := pqLoop_walk hFC (hb ▸ hwk)
    have he : Ev.call f args rets ∈ esA ++ slEvs σ (.callIf (.n (pqW + 11)) Cf.fn.id (pqNextArgs (pqW + 9))) := by
      rw [← hes]; simp
    rcases List.mem_append.mp he with he | he
    · rcases hcall hA' he with rfl | ⟨hf, rfl, rfl⟩
      · rw [hsl] at hS; cases hS
      · rw [hsp f hf, Option.some.injEq] at hS
        subst hS
        refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ⟨_, hsm, ?_⟩)⟩
        show ChainCells w rd ((Cf.fn.params.map σ).getD 2 0) ((Cf.fn.params.map σ).getD 0 0) y
        rw [hps]
        exact hy
    · exact absurd (callIf_call he).1 hne
  · -- the next iteration's records: those before, and the path's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', hes, -⟩ := pqLoop_walk hFC (hb ▸ hwk)
    have hnot : Ev.call Cf.fn.id args [] ∉ esA := fun he ↦ by
      rcases hcall hA' he with h | ⟨h, -⟩
      · exact hnl' h
      · exact hnp h
    obtain ⟨hpre, hin⟩ := prefix_of_mem hes hnot
    obtain ⟨-, rfl, -, -⟩ := callIf_call hin
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ?_)⟩
    change ChainCells w rd (((pqNextArgs (pqW + 9)).map σ).getD 2 0) (((pqNextArgs (pqW + 9)).map σ).getD 0 0) y at hy
    rw [hnext] at hy
    rcases chainCells_succ hy with h | h
    · refine .inl ⟨_, hsm, ?_⟩
      show ChainCells w rd ((Cf.fn.params.map σ).getD 2 0) ((Cf.fn.params.map σ).getD 0 0) y
      rw [hps]
      exact h
    · obtain ⟨f, hf, he⟩ := dispatch_mem_walk hA' hdisp
      refine .inr ⟨f, _, _, pcsPathSem w, hpre _ he, hsp f hf, ?_⟩
      show RecCells w rd (σ pqRec) y
      rw [hrec]
      exact h
  · -- the return set: the own fold, or the next iteration's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', rfl, rfl⟩ := pqLoop_walk hFC (hb ▸ hwk)
    obtain ⟨m, i, N, hm, hi, hN, e4, e0, e1, j, hj, k, hik, hkN, hmk, rfl⟩ := hy
    simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e4 e0 e1 hmk ⊢
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (e4.symm.trans hnl)
    rw [show n - 1 + 1 = n by omega] at hj
    rw [one_mul] at hik hkN
    rcases hR i e0 j hj k hik hmk with hlt | hown
    · -- a later query: the next iteration's, its call taken
      have hne : σ (.n (pqW + 11)) ≠ 0 := by
        rw [show pqW + 11 = pqW + 9 + 2 from rfl, hguard, e0, e1, ← pow_succ, ne_eq, e_add_eq_zero_iff]
        intro h
        have := exp_inj (by omega) hN h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, pqNextArgs (pqW + 9), [], pqLoopSem w,
        List.mem_append_right _ (callIf_mem hne), hsm, ?_⟩))
      show oqTop 1 rd ((pqNextArgs (pqW + 9) ++ []).map σ) _
      rw [List.append_nil, hnext]
      refine ⟨n - 1, i + 1, N, hm, by omega, hN, hnl, by rw [e0, pow_succ]; rfl, e1, j, by omega, k, ?_, ?_, hmk, rfl⟩
      · rw [one_mul]; exact hlt
      · rw [one_mul]; exact hkN
    · -- the own query: the load of its record's fold
      have hload : Stmt.atom (.load pqFold pqQuery qFold) ∈ pqLoopA base w :=
        pqLoopA_mem_record (by simp [pqRecordA])
      refine .inl (.inr ⟨.atom (.load pqFold pqQuery qFold),
        List.mem_append_left _ (atom_mem_walk hA' hload), ?_⟩)
      show foldAddr _ j = cellAt σ pqQuery qFold
      rw [cellAt, hown, limb_mul_gen_pow, foldAddr, Nat.add_comm]

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
