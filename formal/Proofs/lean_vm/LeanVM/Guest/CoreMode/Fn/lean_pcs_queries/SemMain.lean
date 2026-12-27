/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.SemMain

  `lean_pcs_queries`' semantic contract's obligations (`CoreMode.SemF`): every query's fold at return.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.B1.LeanPcs.QueriesT
public import LeanVM.Core.Memory.Straight
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.LeanPcs.PathCommon
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits

/-!
# `lean_pcs_queries`: every query's fold

`lean_pcs_queries` (`pqMainT`) needs at entry the windows' cells of the level's queries and guarantees at
return every query's fold (`pqSem w`), the run its static signature does not give (`pqXpost`). Every
query holds a path's mark `g^k`, `k < n` (`hcov`, from the level's marks), so its fold is in the
loop's return set at `xi = 1` (`oqTop 1`), the loop called since `n ≥ 1`. The loop's entry set at
`xi = 1` is the windows' cells, the function's own entry set: no record is before the first path.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanVM.Core.Value LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-- The exempt run's cells at a frame's words: the fold cells of the level whose records and count's
word are the words `3` and `5`. -/
theorem pqXpost_cells {ws : List E} {n : ℕ} (hn : n < 2 ^ 32) (hN : slotW ws 5 = gen ^ n)
    {y : K} (hy : pqXpost.Set (slotW ws) y) : Folds (slotW ws 3) n y := by
  obtain ⟨ylo, yhi, j, -, hhi, -, hj1, hyeq⟩ := hy
  simp only [pqXpost, idxC, baseC] at hhi hyeq
  have hhv : CCell.valW (slotW ws) { bases := [(5, 1)], off := 0 } = ofK (addressOfIndex n) := by
    simp only [CCell.valW, prodW, pow_one, mul_one, hN]
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, Value.gen_pow_eq_ofK]
  rw [hhv, rep_of (lt_trans hn (by decide)), Option.some.injEq] at hhi
  subst hhi
  refine ⟨j, hj1, hyeq.trans ?_⟩
  simp only [CCell.valW, prodW, pow_one, one_mul, mul_one]
  rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, foldAddr, addressOfIndex, addressOfIndex,
      addressOfIndex,
    ← pow_add]

/-- The function's statements before its `ret`. -/
private def pqMainP (loop : FnId) : List Stmt :=
  pqMainA ++ [.callIf (.n (pqmT + 10)) loop (.n (pqmT + 11) :: pqMainRest),
    .atom (.const (.n (pqmT + 12)) (word 0 0))]

private theorem pqMain_body (loop : FnId) :
    pqMainT loop = pqMainP loop ++ [.ret [.n (pqmT + 12)]] := by
  simp [pqMainT, pqMainP]

private theorem pqMainA_allAtoms : AllAtoms pqMainA :=
    allAtoms_atoms [_, _, _, _, _, _, _, _, _, _, _, _, _]

/-- **`lean_pcs_queries`' obligations**: for core data whose body is the template over its loop (contract
`pqLoopSem w`, another function), whose contract is `pqSem w`, its run exempt at return every
query's fold (`pqXpost`); given `n_g = g^n` queries, each marked by a path (`MarksCover`). -/
theorem pqMain_semF {rd : Reader} {w : ℕ} {loop : FnId} {Cf : CFun} {σ : Val}
    (hbody : Cf.fn.body = pqMainT loop) (hpar : Cf.fn.params = pqMainParams)
    (hsm : Cf.sm Cf.fn.id = some (pqSem w)) (hsml : Cf.sm loop = some (pqLoopSem w))
    (hne : loop ≠ Cf.fn.id) (hxpre : Cf.xpre = []) (hxpost : ∀ q ∈ Cf.xpost, q = pqXpost)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n : ℕ} (hn : n < 2 ^ 32) (hNv : σ pqmN = gen ^ n)
    (hcov : EndExec.MarksCover rd (σ pqmQueries) 0 n) :
    SemF Cf rd σ := by
  have hw : walk σ Cf.fn.body = .ret ((pqMainP loop).flatMap (slEvs σ)) [.n (pqmT + 12)] := by
    rw [hbody, pqMain_body]
    exact walk_straight σ _ _ rfl
  have hps :
      Cf.fn.params.map σ = [σ pqmCap, σ pqmFlags, σ pqmEqw, σ pqmQueries, σ pqmTabs, σ pqmN] := by
    rw [hpar]; rfl
  have hat : ∀ a, Stmt.atom a ∈ pqMainA → a.Holds rd σ := fun a ha ↦
    hholds _ _ hw _ (List.mem_flatMap.mpr ⟨_, List.mem_append_left _ ha, List.mem_singleton_self _⟩)
  have c7 : σ (.n (pqmT + 7)) = oqGInv := hat (.const _ _) (by simp [pqMainA])
  have m8 : σ pqmNLast = σ pqmN * σ (.n (pqmT + 7)) := hat (.mul _ _ _) (by simp [pqMainA])
  have c9 : σ (.n (pqmT + 9)) = 1 := (hat (.const _ _) (by simp [pqMainA])).trans word_one
  have a10 : σ (.n (pqmT + 10)) = σ (.n (pqmT + 9)) + σ pqmN := hat (.add _ _ _) (by simp [pqMainA])
  have c11 : σ (.n (pqmT + 11)) = 1 := (hat (.const _ _) (by simp [pqMainA])).trans word_one
  -- a call event is the loop's
  have hcall : ∀ {es vs f args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call f args rets ∈ es →
      f = loop ∧ args = .n (pqmT + 11) :: pqMainRest ∧ rets = [] :=
          fun {es vs f args rets} hwk he ↦ by
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.1, pqMainP, List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨st, hst, hes⟩ := List.mem_flatMap.mp he
      obtain ⟨a, rfl⟩ := pqMainA_allAtoms st hst
      simp [slEvs] at hes
    · rw [List.flatMap_cons, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨rfl, rfl, rfl, -⟩ := callIf_call he
        exact ⟨rfl, rfl, rfl⟩
      · simp [slEvs] at he
  -- a query's fold is in the loop's return set at `xi = 1`, its call taken since `n ≥ 1`
  have hfold : ∀ y, Folds (σ pqmQueries) n y → ∃ f args rets S,
      Ev.call f args rets ∈ (pqMainP loop).flatMap (slEvs σ) ∧ Cf.sm f = some S ∧
      S.post rd ((args ++ rets).map σ) y := by
    rintro y ⟨j, hj, rfl⟩
    have h10 : σ (.n (pqmT + 10)) ≠ 0 := by
      rw [a10, c9, hNv, ne_eq, e_add_eq_zero_iff]
      intro h
      have := (gen_pow_eq_one_iff (a := n) (by omega)).mp h.symm
      omega
    have hnl : σ pqmNLast = gen ^ (n - 1) := by
      rw [m8, c7, hNv, show n = n - 1 + 1 by omega, pow_succ, mul_assoc, gen_mul_oqGInv, mul_one,
        show n - 1 + 1 - 1 = n - 1 by omega]
    obtain ⟨k, hk, hmk⟩ := hcov j hj
    rw [show oqMark 0 k = gen ^ k by simp [oqMark]] at hmk
    refine ⟨loop, .n (pqmT + 11) :: pqMainRest, [], pqLoopSem w, ?_, hsml, ?_⟩
    · rw [pqMainP, List.flatMap_append]
      refine List.mem_append_right _ ?_
      rw [List.flatMap_cons]
      exact List.mem_append_left _ (callIf_mem h10)
    · exact ⟨n - 1, 0, n, by omega, by norm_num, hn, hnl, by rw [pow_zero]; exact c11, hNv,
        j, by omega, k,
        Nat.zero_le _, by omega, hmk, rfl⟩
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
  · -- the loop's call: the windows' cells are the own entry set's, and no record is before the
    -- first path
    obtain ⟨rfl, rfl, rfl⟩ := hcall hwk (List.mem_append_right _ List.mem_cons_self)
    rw [hsml, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    have hy' : ChainCells w rd (σ pqmLinks) (σ (.n (pqmT + 11))) y ∨
        (∃ m, m < 2 ^ 32 ∧ σ pqmN = gen ^ m ∧ QWin w rd (σ pqmQueries) m y) ∨
        ChainPtr w rd (σ pqmLinks) (σ (.n (pqmT + 11))) y := hy
    rw [c11] at hy'
    rcases hy' with h | h | h
    · exact absurd h recChain_one
    · refine .inr (.inl ⟨_, hsm, ?_⟩)
      show ∃ m, m < 2 ^ 32 ∧ (Cf.fn.params.map σ).getD 5 0 = gen ^ m ∧
        QWin w rd ((Cf.fn.params.map σ).getD 3 0) m y
      rw [hps]
      exact h
    · exact absurd h recChain_one
  · -- the return set: the loop's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    rw [hw, Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    obtain ⟨m, hm, e5, hf⟩ := hy
    rw [hps] at e5 hf
    change σ pqmN = gen ^ m at e5
    change Folds (σ pqmQueries) m y at hf
    obtain rfl : m = n := exp_inj hm hn (e5.symm.trans hNv)
    exact .inr (.inl (.inr (hfold y hf)))
  · -- the exempt run: every query's fold, the loop's
    obtain rfl := hxpost q hq
    rw [hw, Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    have h5 : slotW (Cf.fn.params.map σ ++ [V.n (pqmT + 12)].map σ) 5 = gen ^ n := by
      rw [hps]; exact hNv
    have hf := pqXpost_cells hn h5 hy
    rw [show slotW (Cf.fn.params.map σ ++ [V.n (pqmT + 12)].map σ) 3 =
        σ pqmQueries by rw [hps]; rfl] at hf
    exact .inr (.inr (hfold y hf))

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_queries
