/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemMain

  `opening_queries`' semantic contract's obligations (`CoreMode.SemF`): every query's fold at return.
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
import LeanVM.Guest.CoreMode.HeapCRun
public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
import LeanVM.Core.StmtsAppend
public import LeanVM.Core.Memory.Straight
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.NormNum

/-!
# `opening_queries`: every query's fold

`opening_queries` (`oqMainT`) guarantees at return every query's fold (`oqSem`), the run its static signature does not
give (`oqXpost`). Every query holds a path's mark `oqMark odd k`, `k < n = odd + c·N` (`hcov`, from the level's
marks): at `k < odd` it is `opening_first`'s, the query marked `0` (`oqFirstAt`), called since `odd_g = g`; otherwise
its mark is `g^(k - odd)`, in its loop's return set at `x = 1` (`oqTop`), the loop called since `N ≥ 1`.

Its callees' entry sets: `opening_first`'s windows at `links[0]` and the loop's at `links·odd_g`: none at `links[0]`,
which the function sets to `0`; at `links[1]`, `opening_first`'s run's windows, its return set.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-! ## Deeper -/

/-- The function's start deeper. -/
def oqMain0P : List Stmt :=
  [.atom (.const (.n 9) (word 4 0)), .atom (.mul (.n 10) (.n oqMN) (.n 9)),
    .atom (.hint (.allocDyn (.n 11) (.n 10))), .atom (.const (.n 12) (word 0 0)),
    .atom (.load (.n 12) (.n 11) 0), .atom (.const (.n 13) (word 1 0)),
    .atom (.add (.n 14) (.n 13) (.n oqMN)), .atom (.const (.n 15) (word 1 0))]

/-- The loop's arguments deeper. -/
def oqMain0Args : List V :=
  [.n 15, .n oqMN, .n 11, .n oqMQueries, .n oqMNLast, .n oqMZeros, .n oqMEqw, .n oqMTabs, .n oqMCap, .n oqMFlags]

/-- The loop's call deeper. -/
def oqMain0C (loop : FnId) : Stmt := .callIf (.n 14) loop oqMain0Args

theorem oqMain0_body {s : Oq} (hb : s.base = 0) (first loop : FnId) :
    oqMainT s first loop = (oqMain0P ++ [oqMain0C loop]) ++ [.ret []] := by
  simp only [oqMainT, oqMainA, hb, zero_ne_one, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, oqMain0P, oqMain0C]
  rfl

/-- The exempt run's cells at a frame's words: the fold cells of the level whose records and last query's word are
the words `3` and `7`. -/
theorem oqXpost_cells {ws : List E} {n : ℕ} (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : slotW ws 7 = gen ^ (n - 1))
    {y : K} (hy : oqXpost.Set (slotW ws) y) : ∃ j < n, y = foldAddr (slotW ws 3) j := by
  obtain ⟨ylo, yhi, j, -, hhi, -, hj1, hyeq⟩ := hy
  simp only [oqXpost, idxC] at hhi hyeq
  have hhv : CCell.valW (slotW ws) { bases := [(7, 1)], off := 1 } = ofK (addressOfIndex n) := by
    simp only [CCell.valW, prodW, pow_one, mul_one, hnl]
    rw [← Value.gen_eq_ofK, ← pow_succ, show n - 1 + 1 = n by omega, Value.gen_pow_eq_ofK]
  rw [hhv, rep_of (lt_of_le_of_lt hn (by decide)), Option.some.injEq] at hhi
  subst hhi
  refine ⟨j, hj1, hyeq.trans ?_⟩
  simp only [CCell.valW, prodW, pow_one, one_mul, mul_one]
  rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, foldAddr, addressOfIndex, addressOfIndex, addressOfIndex,
    ← pow_add]

/-- **`opening_queries`' obligations deeper**: for core data whose body is the template over its loop (contract
`oqLoopSem 0 pd`, another function), whose contract is `oqSem`, its run exempt at return every query's fold
(`oqXpost`); given `n = N` queries, `N` the loop's count, each marked by a path (`MarksCover`). -/
theorem oqMain0_semF {rd : Reader} {s : Oq} {first loop : FnId} {Cf : CFun} (hb0 : s.base = 0)
    (hbody : Cf.fn.body = oqMainT s first loop) (hpar : Cf.fn.params = oqMainParams)
    (hsm : Cf.sm Cf.fn.id = some oqSem) (hsml : Cf.sm loop = some (oqLoopSem 0 s.pd)) (hne : loop ≠ Cf.fn.id)
    (hxpre : Cf.xpre = []) (hxpost : ∀ q ∈ Cf.xpost, q = oqXpost)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n N : ℕ} (hN : N < 2 ^ 32) (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ (.n oqMNLast) = gen ^ (n - 1))
    (hNv : σ (.n oqMN) = gen ^ N) (hnN : n = N)
    (hcov : EndExec.MarksCover rd (σ (.n oqMQueries)) 0 n) :
    SemF Cf rd σ := by
  have hw : walk σ Cf.fn.body = .ret ((oqMain0P ++ [oqMain0C loop]).flatMap (slEvs σ)) [] := by
    rw [hbody, oqMain0_body hb0]
    exact walk_straight σ [] _ rfl
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7), σ (.n 8)] := by rw [hpar]; rfl
  have hat : ∀ a, Stmt.atom a ∈ oqMain0P → a.Holds rd σ := fun a ha ↦
    hholds _ _ hw _ (List.mem_flatMap.mpr ⟨_, List.mem_append_left _ ha, List.mem_singleton_self _⟩)
  have e12 : σ (.n 12) = 0 := (hat (.const _ _) (by simp [oqMain0P])).trans word_zero
  have l12 : LoadHolds rd (σ (.n 11)) 0 (σ (.n 12)) := hat (.load _ _ _) (by simp [oqMain0P])
  have e13 : σ (.n 13) = 1 := (hat (.const _ _) (by simp [oqMain0P])).trans word_one
  have e14 : σ (.n 14) = σ (.n 13) + σ (.n oqMN) := hat (.add _ _ _) (by simp [oqMain0P])
  have e15 : σ (.n 15) = 1 := (hat (.const _ _) (by simp [oqMain0P])).trans word_one
  -- a call event is the loop's
  have hcall : ∀ {es vs f args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call f args rets ∈ es →
      f = loop ∧ args = oqMain0Args ∧ rets = [] ∧ σ (.n 14) ≠ 0 := fun {es vs f args rets} hwk he ↦ by
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.1, List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨st, hst, hes⟩ := List.mem_flatMap.mp he
      simp only [oqMain0P, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slEvs] at hes
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      exact callIf_call he
  -- a query's fold is in the loop's return set at `x = 1`, its call taken since `N ≥ 1`
  have hne14 : σ (.n 14) ≠ 0 := by
    rw [e14, e13, hNv, ne_eq, e_add_eq_zero_iff]
    intro h
    have := (gen_pow_eq_one_iff (a := N) (by omega)).mp h.symm
    omega
  have hcallL : Ev.call loop oqMain0Args [] ∈ (oqMain0P ++ [oqMain0C loop]).flatMap (slEvs σ) := by
    rw [List.flatMap_append]
    refine List.mem_append_right _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact callIf_mem hne14
  have hfold : ∀ j < n, (oqLoopSem 0 s.pd).post rd (oqMain0Args.map σ ++ ([] : List V).map σ)
      (foldAddr (σ (.n oqMQueries)) j) := fun j hj ↦ by
    obtain ⟨k, hk, hmk⟩ := hcov j hj
    rw [show oqMark 0 k = gen ^ k by simp [oqMark]] at hmk
    refine ⟨n - 1, 0, N, by omega, by norm_num, hN, hnl, by rw [pow_zero]; exact e15, hNv, j, by omega, k,
      Nat.zero_le _, by simp only [oqC_zero, one_mul]; omega, hmk, rfl⟩
  refine
    { own := fun S hS ↦ ?_
      call := fun t f _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk _ ↦
        absurd (hcall hwk (List.mem_append_right _ List.mem_cons_self)).1.symm hne
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs hwk q hq y hy ↦ ?_ }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]
    rfl
  · -- the loop's call: no run before at `links[0]`
    obtain ⟨rfl, rfl, rfl, -⟩ := hcall hwk (List.mem_append_right _ List.mem_cons_self)
    rw [hsml, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨w, hw0, hlw, -⟩ := hy
    simp only [oqMain0Args, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, oqC_zero,
      pow_one, e15, mul_one] at hlw
    exact absurd ((loadHolds_unique hlw l12).trans e12) hw0
  · -- the return set: the loop's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨m, hm, e7, j, hj, rfl⟩ := hy
    simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e7 ⊢
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (e7.symm.trans hnl)
    rw [show n - 1 + 1 = n by omega] at hj
    exact .inr (.inl (.inr ⟨loop, oqMain0Args, [], oqLoopSem 0 s.pd, hcallL, hsml, hfold j hj⟩))
  · -- the exempt run: every query's fold, the loop's
    obtain rfl := hxpost q hq
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨j, hj, rfl⟩ := oqXpost_cells hn hn1 (by rw [List.map_nil, List.append_nil, hps]; exact hnl) hy
    rw [show slotW (Cf.fn.params.map σ ++ ([] : List V).map σ) 3 = σ (.n oqMQueries) by
      rw [List.map_nil, List.append_nil, hps]; rfl]
    exact .inr (.inr ⟨loop, oqMain0Args, [], oqLoopSem 0 s.pd, hcallL, hsml, hfold j hj⟩)

/-! ## Level 0 -/

/-- The function's start at level 0, before its parity test. -/
def oqMain1P : List Stmt :=
  [.atom (.mul (.n 9) (.n oqMN) (.n oqMN)), .atom (.const (.n 10) (word 2 0)),
    .atom (.mul (.n 11) (.n 9) (.n 10)), .atom (.const (.n 12) (word 2 0)),
    .atom (.mul (.n 13) (.n 11) (.n 12)), .atom (.hint (.allocDyn (.n 14) (.n 13))),
    .atom (.const (.n 15) (word 0 0)), .atom (.load (.n 15) (.n 14) 0),
    .atom (.const (.n 16) (word 1 0)), .atom (.add (.n 17) (.n oqMOdd) (.n 16))]

/-- `opening_first`'s arguments. -/
def oqMainFArgs : List V :=
  [.n oqMCap, .n oqMFlags, .n oqMEqw, .n oqMQueries, .n 14, .n oqMTabs, .n oqMNLast, .n oqMZeros]

/-- The odd branch: `odd_g = g`, `opening_first`'s call. -/
def oqMain1B (first : FnId) : List Stmt :=
  [.atom (.const (.n 18) (word 2 0)), .atom (.assertEq (.n oqMOdd) (.n 18)), .call first oqMainFArgs []]

/-- The function's start at level 0, after its parity test. -/
def oqMain1Q : List Stmt :=
  [.atom (.mul (.n 19) (.n 14) (.n oqMOdd)), .atom (.const (.n 20) (word 1 0)),
    .atom (.add (.n 21) (.n 20) (.n oqMN)), .atom (.const (.n 22) (word 1 0))]

/-- The loop's arguments at level 0. -/
def oqMain1Args : List V :=
  [.n 22, .n oqMN, .n 19, .n oqMQueries, .n oqMNLast, .n oqMZeros, .n oqMEqw, .n oqMTabs, .n oqMCap, .n oqMFlags]

/-- The loop's call at level 0. -/
def oqMain1C (loop : FnId) : Stmt := .callIf (.n 21) loop oqMain1Args

theorem oqMain1_body {s : Oq} (hb : s.base = 1) (first loop : FnId) :
    oqMainT s first loop = oqMain1P ++ .ite (.n 17) [] (oqMain1B first) :: ((oqMain1Q ++ [oqMain1C loop]) ++ [.ret []]) := by
  simp only [oqMainT, oqMainA, hb, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, oqMain1P, oqMain1B, oqMain1Q,
    oqMain1C, oqMain1Args, oqMainFArgs]
  rfl

/-- The events of the odd branch, taken when `odd_g + 1 ≠ 0`. -/
noncomputable def oqMain1E (first : FnId) : List Ev :=
  if σ (.n 17) = 0 then [] else (oqMain1B first).flatMap (slEvs σ)

/-- **The function's path at level 0.** -/
theorem oqMain1_walk {s : Oq} (hb : s.base = 1) (first loop : FnId) :
    walk σ (oqMainT s first loop) = .ret (oqMain1P.flatMap (slEvs σ) ++
      (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ (oqMain1Q ++ [oqMain1C loop]).flatMap (slEvs σ)))) [] := by
  rw [oqMain1_body hb, walk_append_seq, walk_straight_fall σ _ rfl, walk, walk1, walk_straight σ [] _ rfl, oqMain1E]
  by_cases h : σ (.n 17) = 0
  · simp only [h, ↓reduceIte, walk, Out.pre, Out.seq, List.nil_append, List.singleton_append]
  · simp only [h, ↓reduceIte]
    rw [walk_straight_fall σ _ rfl]
    simp only [Out.pre, Out.seq, List.cons_append, List.nil_append]

/-- **`opening_queries`' obligations at level 0**: for core data whose body is the template over `opening_first`
(contract `oqFirstSem pd`) and its loop (`oqLoopSem 1 pd`), three distinct functions, whose contract is `oqSem`, its run
exempt at return every query's fold (`oqXpost`); given `odd_g = g^odd`, `odd ≤ 1`, and `n = odd + 2·N` queries, each
marked by a path (`MarksCover`). -/
theorem oqMain1_semF {rd : Reader} {s : Oq} {first loop : FnId} {Cf : CFun} (hb1 : s.base = 1)
    (hbody : Cf.fn.body = oqMainT s first loop) (hpar : Cf.fn.params = oqMainParams)
    (hsm : Cf.sm Cf.fn.id = some oqSem) (hsmf : Cf.sm first = some (oqFirstSem s.pd))
    (hsml : Cf.sm loop = some (oqLoopSem 1 s.pd)) (hnf : first ≠ Cf.fn.id) (hnl' : loop ≠ Cf.fn.id)
    (hfl : first ≠ loop) (hxpre : Cf.xpre = []) (hxpost : ∀ q ∈ Cf.xpost, q = oqXpost)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n N odd : ℕ} (hN : N < 2 ^ 32) (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ (.n oqMNLast) = gen ^ (n - 1))
    (hNv : σ (.n oqMN) = gen ^ N) (hodd : odd ≤ 1) (hoddv : σ (.n oqMOdd) = gen ^ odd) (hnN : n = odd + 2 * N)
    (hcov : EndExec.MarksCover rd (σ (.n oqMQueries)) odd n) :
    SemF Cf rd σ := by
  have hw : walk σ Cf.fn.body = _ := hbody ▸ oqMain1_walk hb1 first loop
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7), σ (.n 8)] := by rw [hpar]; rfl
  have hev : ∀ e ∈ oqMain1P.flatMap (slEvs σ) ++
      (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ (oqMain1Q ++ [oqMain1C loop]).flatMap (slEvs σ))),
      e.Holds rd σ := hholds _ _ hw
  have hatP : ∀ a, Stmt.atom a ∈ oqMain1P → a.Holds rd σ := fun a ha ↦
    hev _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_singleton_self _⟩))
  have hatQ : ∀ a, Stmt.atom a ∈ oqMain1Q → a.Holds rd σ := fun a ha ↦
    hev _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_append_left _ ha, List.mem_singleton_self _⟩))))
  have e15 : σ (.n 15) = 0 := (hatP (.const _ _) (by simp [oqMain1P])).trans word_zero
  have l15 : LoadHolds rd (σ (.n 14)) 0 (σ (.n 15)) := hatP (.load _ _ _) (by simp [oqMain1P])
  have e16 : σ (.n 16) = 1 := (hatP (.const _ _) (by simp [oqMain1P])).trans word_one
  have e17 : σ (.n 17) = σ (.n oqMOdd) + σ (.n 16) := hatP (.add _ _ _) (by simp [oqMain1P])
  have e19 : σ (.n 19) = σ (.n 14) * σ (.n oqMOdd) := hatQ (.mul _ _ _) (by simp [oqMain1Q])
  have e20 : σ (.n 20) = 1 := (hatQ (.const _ _) (by simp [oqMain1Q])).trans word_one
  have e21 : σ (.n 21) = σ (.n 20) + σ (.n oqMN) := hatQ (.add _ _ _) (by simp [oqMain1Q])
  have e22 : σ (.n 22) = 1 := (hatQ (.const _ _) (by simp [oqMain1Q])).trans word_one
  -- the odd branch: `odd_g = g`, and `opening_first`'s call
  have hB : σ (.n 17) ≠ 0 → σ (.n oqMOdd) = gen ∧ Ev.call first oqMainFArgs [] ∈ oqMain1E (σ := σ) first := by
    intro h17
    have hE : oqMain1E (σ := σ) first = (oqMain1B first).flatMap (slEvs σ) := by simp only [oqMain1E, h17, ↓reduceIte]
    have h18 : σ (.n 18) = gen := by
      have := hev (.atom (.const (.n 18) (word 2 0))) (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (by rw [hE]; simp [oqMain1B, slEvs]))))
      exact this.trans word_gen
    have ha : σ (.n oqMOdd) + σ (.n 18) = 0 := hev (.atom (.assertEq (.n oqMOdd) (.n 18)))
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [hE]; simp [oqMain1B, slEvs]))))
    exact ⟨(e_add_eq_zero_iff.mp ha).trans h18, by rw [hE]; simp [oqMain1B, slEvs]⟩
  have h17 : σ (.n oqMOdd) ≠ 1 → σ (.n 17) ≠ 0 := fun h h0 ↦ by
    rw [e17, e16, e_add_eq_zero_iff] at h0
    exact h h0
  -- the call events before the loop's: `opening_first`'s, in the odd branch
  have hcallP : ∀ {f args rets}, Ev.call f args rets ∈ oqMain1P.flatMap (slEvs σ) ++
      (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ oqMain1Q.flatMap (slEvs σ))) →
      f = first ∧ args = oqMainFArgs ∧ rets = [] ∧ σ (.n 17) ≠ 0 := fun {f args rets} he ↦ by
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | he | he | he
    · obtain ⟨st, hst, hes⟩ := List.mem_flatMap.mp he
      simp only [oqMain1P, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slEvs] at hes
    · cases he
    · by_cases h0 : σ (.n 17) = 0
      · simp [oqMain1E, h0] at he
      · simp only [oqMain1E, h0, ↓reduceIte, oqMain1B, List.flatMap_cons, List.flatMap_nil, slEvs,
          List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Ev.call.injEq] at he
        exact ⟨he.1, he.2.1, he.2.2, h0⟩
    · obtain ⟨st, hst, hes⟩ := List.mem_flatMap.mp he
      simp only [oqMain1Q, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl <;> simp [slEvs] at hes
  have hsplit : oqMain1P.flatMap (slEvs σ) ++ (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++
      (oqMain1Q ++ [oqMain1C loop]).flatMap (slEvs σ))) = (oqMain1P.flatMap (slEvs σ) ++
        (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ oqMain1Q.flatMap (slEvs σ)))) ++ slEvs σ (oqMain1C loop) := by
    simp
  -- the call events: those before, and the loop's
  have hcall : ∀ {f args rets}, Ev.call f args rets ∈ oqMain1P.flatMap (slEvs σ) ++
      (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ (oqMain1Q ++ [oqMain1C loop]).flatMap (slEvs σ))) →
      (f = first ∧ args = oqMainFArgs ∧ rets = [] ∧ σ (.n 17) ≠ 0) ∨
        (f = loop ∧ args = oqMain1Args ∧ rets = [] ∧ σ (.n 21) ≠ 0) := fun {f args rets} he ↦ by
    rw [hsplit, List.mem_append] at he
    rcases he with he | he
    · exact .inl (hcallP he)
    · obtain ⟨rfl, rfl, rfl, h⟩ := callIf_call he
      exact .inr ⟨rfl, rfl, rfl, h⟩
  -- a query's fold: `opening_first`'s if its mark is `links`, else the loop's at `x = 1`
  have hfold : ∀ j < n, ∃ f args rets S, Ev.call f args rets ∈ oqMain1P.flatMap (slEvs σ) ++
      (Ev.inK (.n 17) :: (oqMain1E (σ := σ) first ++ (oqMain1Q ++ [oqMain1C loop]).flatMap (slEvs σ))) ∧
      Cf.sm f = some S ∧ S.post rd ((args ++ rets).map σ) (foldAddr (σ (.n oqMQueries)) j) := fun j hj ↦ by
    obtain ⟨k, hk, hmk⟩ := hcov j hj
    rcases Nat.lt_or_ge k odd with hko | hko
    · -- `opening_first`'s, called since `odd_g = g`
      obtain rfl : odd = 1 := by omega
      obtain rfl : k = 0 := by omega
      have h1g : σ (.n oqMOdd) ≠ 1 := by
        rw [hoddv]
        intro h
        have := (gen_pow_eq_one_iff (a := 1) (by norm_num)).mp h
        omega
      obtain ⟨-, hf⟩ := hB (h17 h1g)
      rw [show oqMark 1 0 = 0 by simp [oqMark]] at hmk
      refine ⟨first, oqMainFArgs, [], oqFirstSem s.pd, ?_, hsmf, .inl ⟨n - 1, by omega, hnl, j, by omega, hmk, rfl⟩⟩
      simp only [List.mem_append, List.mem_cons]
      exact .inr (.inr (.inl hf))
    · -- the loop's, called since `N ≥ 1`: the mark is `g^(k - odd)`
      have hne21 : σ (.n 21) ≠ 0 := by
        rw [e21, e20, hNv, ne_eq, e_add_eq_zero_iff]
        intro h
        have := (gen_pow_eq_one_iff (a := N) (by omega)).mp h.symm
        omega
      have hmk' : LoadHolds rd (σ (.n oqMQueries)) (qMark + j) (gen ^ (k - odd)) := by
        rw [show oqMark odd k = gen ^ (k - odd) by simp [oqMark]; omega] at hmk
        exact hmk
      refine ⟨loop, oqMain1Args, [], oqLoopSem 1 s.pd, ?_, hsml, ⟨n - 1, 0, N, by omega, by norm_num, hN, hnl,
        by rw [pow_zero]; exact e22, hNv, j, by omega, k - odd, Nat.zero_le _, by simp only [oqC_one]; omega, hmk',
        rfl⟩⟩
      simp only [List.mem_append, List.mem_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact .inr (.inr (.inr (.inr (callIf_mem hne21))))
  refine
    { own := fun S hS ↦ ?_
      call := fun t f _ hne pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk _ ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs hwk q hq y hy ↦ ?_ }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]
    rfl
  · -- `opening_first`'s call: no run before at `links[0]`; the loop's: none, or `opening_first`'s run
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    have hmem : Ev.call f args rets ∈ pre ++ Ev.call f args rets :: es := by simp
    rw [← hes.1] at hmem
    rcases hcall hmem with ⟨hfe, rfl, rfl, -⟩ | ⟨hfe, rfl, rfl, -⟩
    · obtain rfl : first = f := hfe.symm
      rw [hsmf, Option.some.injEq] at hS
      subst hS
      refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
      obtain ⟨w, hw0, hlw, -⟩ := hy
      simp only [oqMainFArgs, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at hlw
      exact absurd ((loadHolds_unique hlw l15).trans e15) hw0
    · obtain rfl : loop = f := hfe.symm
      rw [hsml, Option.some.injEq] at hS
      subst hS
      refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
      obtain ⟨w, hw0, hlw, o, ho, rfl⟩ := hy
      simp only [oqMain1Args, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, oqC_one, e22,
        one_pow, mul_one, e19] at hlw
      by_cases h1 : σ (.n oqMOdd) = 1
      · rw [h1, mul_one] at hlw
        exact absurd ((loadHolds_unique hlw l15).trans e15) hw0
      · obtain ⟨hg, hf⟩ := hB (h17 h1)
        rw [hg, ← pow_one gen, loadHolds_mul_gen_pow] at hlw
        -- `opening_first`'s call comes before the loop's
        have hpre : Ev.call first oqMainFArgs [] ∈ pre := by
          have h2 := hes.1
          rw [hsplit] at h2
          refine (prefix_of_mem h2.symm fun hx ↦ hfl (hcallP hx).1.symm).1 _ ?_
          · simp only [List.mem_append, List.mem_cons]
            exact .inr (.inr (.inl hf))
        refine .inr (.inr ⟨first, oqMainFArgs, [], oqFirstSem s.pd, hpre, hsmf, .inr ⟨w, hw0, ?_, o, ho, rfl⟩⟩)
        simpa only [oqMainFArgs, List.append_nil, List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero, Nat.add_zero] using hlw
  · -- no call of itself
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    have hmem : Ev.call Cf.fn.id args [] ∈ pre ++ Ev.call Cf.fn.id args [] :: es := by simp
    rw [← hes.1] at hmem
    rcases hcall hmem with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h.symm hnf
    · exact absurd h.symm hnl'
  · -- the return set: every query's fold
    rw [hsm, Option.some.injEq] at hS
    subst hS
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨m, hm, e7, j, hj, rfl⟩ := hy
    simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e7 ⊢
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (e7.symm.trans hnl)
    rw [show n - 1 + 1 = n by omega] at hj
    exact .inr (.inl (.inr (hfold j hj)))
  · -- the exempt run: every query's fold
    obtain rfl := hxpost q hq
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨j, hj, rfl⟩ := oqXpost_cells hn hn1 (by rw [List.map_nil, List.append_nil, hps]; exact hnl) hy
    rw [show slotW (Cf.fn.params.map σ ++ ([] : List V).map σ) 3 = σ (.n oqMQueries) by
      rw [List.map_nil, List.append_nil, hps]; rfl]
    exact .inr (.inr (hfold j hj))

end

end LeanVM.Guest.CoreMode.Own.opening_queries
