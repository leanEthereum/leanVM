/-
  LeanVM.Guest.B1.Whir.ResLoop

  The residual loop of `open_stacked` (`resBatch` queries' `residual_query` an iteration, two chains
  by `μ = 1/λ`), soundly.
-/

module

public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Whir.ResQuery
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.DataSpecP
public import LeanVM.Guest.QueryRecord
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The residual loop

A residual step (`osResStep`) reads a query's position `p` and its row's fold `f` and runs
`h ← (h + P(p))·μ`, `hh ← (hh + f)·μ`, `P` the level's `residual_query` product: `osResSteps_val`,
the chains `resFold` over the queries read. A loop reads a query through a `QRead` (`posRead`: its position; `foldRead`: its position and its fold). At
`x = g^j` a batches' loop's iteration reads the queries `bj .. bj + b - 1` at `qpos·g^po·x^b`
(`b = resBatch`), `h, hh = chain[2j], chain[2j + 1]`, and stores `chain[2j + 2], chain[2j + 3]`
(`ResIterG`). `resChainG`: from `chain[0], chain[1]`, `chain[2j], chain[2j + 1]` are the chains over
the first `bj` queries. `chain_mul_pow`: `λ^n` times a chain from `0` is `Σ_k λ^k d_k`.

The loops' frames, at `np` parameters, are `level_residual`'s and `level_residual_sum`'s
(`resLoop1Body`, `resLoop2Body`, `resBodyA`): `res1_stepG` and `res2_stepG` read an iteration off
its steps or block, `resBodyG_sound` the body off its loops.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- How a loop over a level's queries reads query `i` from a pointer: a relation that shifts with
the pointer and holds of at most one item. -/
structure QRead (α : Type) where
  holds : E → ℕ → α → Prop
  shift : ∀ (p : E) (j i : ℕ) (v : α), holds (p * gen ^ j) i v ↔ holds p (j + i) v
  unique : ∀ {p : E} {i : ℕ} {v v' : α}, holds p i v → holds p i v' → v = v'

/-- A query's position. -/
def posRead (rd : Reader) : QRead E where
  holds p i v := LoadHolds rd p i v
  shift := loadHolds_mul_gen_pow rd
  unique h h' := loadHolds_unique h h'

/-- A query's position and its row's fold. -/
def foldRead (rd : Reader) : QRead (E × E) where
  holds p i v := LoadHolds rd p i v.1 ∧ LoadHolds rd p (qFold + i) v.2
  shift p j i v := by
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, show j + (qFold + i) = qFold + (j + i) by omega]
  unique h h' := Prod.ext (loadHolds_unique h.1 h'.1) (loadHolds_unique h.2 h'.2)

/-- The items read at the indices below `n` are the items there. -/
theorem QRead.eq_map {α : Type} (R : QRead α) {p : E} {g : ℕ → α} {n : ℕ} {ps : List α}
    (h : List.Forall₂ (fun i v ↦ R.holds p i v) (List.range n) ps) (hg : ∀ i < n, R.holds p i (g i)) :
    ps = (List.range n).map g := by
  have hl : ps.length = n := by simpa using h.length_eq.symm
  refine List.ext_getElem (by simp [hl]) fun i h1 _ ↦ ?_
  have hi : i < n := by omega
  have h2 := (List.forall₂_iff_get.mp h).2 i (by simpa using hi) h1
  simp only [List.get_eq_getElem, List.getElem_range] at h2
  rw [List.getElem_map, List.getElem_range]
  exact R.unique h2 (hg i hi)

/-- A step of the two chains at a query's position `q.1` and fold `q.2`: `h ← (h + P(p))·μ`,
`hh ← (hh + f)·μ`. -/
def resStep (P : E → E) (mu : E) (a : E × E) (q : E × E) : E × E :=
  ((a.1 + P q.1) * mu, (a.2 + q.2) * mu)

/-- The two chains over the queries `qs` (`resStep`). -/
def resFold (P : E → E) (mu : E) (a : E × E) (qs : List (E × E)) : E × E :=
  qs.foldl (resStep P mu) a

/-- **A chain times `λ^n`**, `λ·μ = 1`, from `a`: `a + Σ_k λ^k d_k`. -/
theorem chain_mul_pow {lam mu : E} (hlm : lam * mu = 1) (d : E → E) :
    ∀ (ps : List E) (a : E), lam ^ ps.length * ps.foldl (fun a p ↦ (a + d p) * mu) a =
      a + ∑ k ∈ Finset.range ps.length, lam ^ k * d (ps.getD k 0)
  | [], a => by simp
  | p :: ps, a => by
    have ih := chain_mul_pow hlm d ps ((a + d p) * mu)
    rw [List.foldl_cons, List.length_cons, pow_succ', mul_assoc, ih, Finset.sum_range_succ', mul_add,
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul]
    have e : lam * ((a + d p) * mu) = a + d p := by linear_combination (a + d p) * hlm
    rw [e]
    have e2 : ∀ k, lam * (lam ^ k * d (ps.getD k 0)) = lam ^ (k + 1) * d (ps.getD k 0) :=
      fun k ↦ by ring
    simp only [e2]
    ring

/-- **A chain of the values `v k`, `k < n`, times `λ^n`**, `λ·μ = 1`, from `0`: `Σ_k λ^k v_k`. -/
theorem chain_range_mul_pow {lam mu : E} (hlm : lam * mu = 1) (v : ℕ → E) (n : ℕ) :
    lam ^ n * ((List.range n).map v).foldl (fun a x ↦ (a + x) * mu) 0 =
      ∑ k ∈ Finset.range n, lam ^ k * v k := by
  have h := chain_mul_pow hlm (fun x ↦ x) ((List.range n).map v) 0
  rw [List.length_map, List.length_range, zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hk), List.getElem_map,
    List.getElem_range]

theorem resFold_fst (P : E → E) (mu : E) :
    ∀ (qs : List (E × E)) (a : E × E),
      (resFold P mu a qs).1 = (qs.map Prod.fst).foldl (fun x p ↦ (x + P p) * mu) a.1
  | [], _ => rfl
  | q :: qs, a => by
    simp only [resFold, resStep, List.foldl_cons, List.map_cons] at *
    exact resFold_fst P mu qs _

theorem resFold_snd (P : E → E) (mu : E) :
    ∀ (qs : List (E × E)) (a : E × E),
      (resFold P mu a qs).2 = (qs.map Prod.snd).foldl (fun x v ↦ (x + v) * mu) a.2
  | [], _ => rfl
  | q :: qs, a => by
    simp only [resFold, resStep, List.foldl_cons, List.map_cons] at *
    exact resFold_snd P mu qs _

/-- **The residual steps**: each reads its query at `pp·g^j` and advances the chains. -/
theorem osResSteps_val {C : CallRel} {σ : Val} {pp bd ro vo ncols mu : ℕ} (hn : 1 ≤ ncols) {D : ℕ → E}
    (hD : ∀ s < ncols, LoadHolds rd (σ (.n bd)) (ro + s) (D s)) :
    ∀ (js : List ℕ) (h hh k : ℕ), AllOk C rd σ (osResSteps pp bd ro vo ncols mu js h hh k).1 →
      ∃ qs : List (E × E), List.Forall₂ (fun j q ↦ (foldRead rd).holds (σ (.n pp)) j q) js qs ∧
        (σ (.n (osResSteps pp bd ro vo ncols mu js h hh k).2.1),
          σ (.n (osResSteps pp bd ro vo ncols mu js h hh k).2.2.1)) =
          resFold (fun x ↦ residualProd (osVals vo ncols) x D ncols) (σ (.n mu)) (σ (.n h), σ (.n hh)) qs
  | [], h, hh, k, _ => ⟨[], .nil, by simp [osResSteps, resFold]⟩
  | j :: js, h, hh, k, hok => by
    simp only [osResSteps, osResStep] at hok ⊢
    rw [allOk_append, allOk_append, allOk_cons] at hok
    obtain ⟨⟨⟨hl, hq⟩, hc⟩, hr⟩ := hok
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul,
      osLd, osAdd, osMul] at hl hc
    have p1 := osResQuery_val hn hD hq
    obtain ⟨qs, hF, hqs⟩ := osResSteps_val hn hD js _ _ _ hr
    obtain ⟨a1, m1, lf, a2, m2⟩ := hc
    refine ⟨(σ (.n k), σ (.n ((osResQuery k bd ro vo ncols (k + 1)).2.2 + 2))) :: qs, .cons ⟨hl, lf⟩ hF, ?_⟩
    rw [hqs, resFold, resFold, List.foldl_cons, resStep, m1, a1, m2, a2, p1]

/-! ## Flatness -/

theorem osResChain_flat (bd ro vo : ℕ) : ∀ (f t ch pe k : ℕ),
    (osResChain bd ro vo f t ch pe k).1.all Stmt.flat = true
  | 0, _, _, _, _ => rfl
  | f + 1, t, ch, pe, k => by
    unfold osResChain
    simp [Stmt.flat, osResChain_flat bd ro vo f]

theorem osNovelLevel_flat (hp ho : ℕ) (ins : Option (List ℕ)) (nIn w : ℕ) :
    ∀ (f k : ℕ), (osNovelLevel hp ho ins nIn w f k).1.all Stmt.flat = true
  | 0, _ => rfl
  | f + 1, k => by
    unfold osNovelLevel
    simp only [List.all_append, osNovelLevel_flat hp ho ins nIn w f, Bool.and_true]
    rcases ins with _ | vs <;> split_ifs <;> simp [Stmt.flat]

theorem osNovelLevels_flat (hp ho n nbits : ℕ) (ws : List ℕ) :
    ∀ (f i : ℕ) (ins : Option (List ℕ)) (k : ℕ),
      (osNovelLevels hp ho n nbits ws f i ins k).1.all Stmt.flat = true
  | 0, _, _, _ => rfl
  | f + 1, i, ins, k => by
    unfold osNovelLevels
    simp only [List.all_append, osNovelLevel_flat, osNovelLevels_flat hp ho n nbits ws f,
      Bool.and_self]

theorem osResQuery_flat (pos bd ro vo ncols k : ℕ) :
    (osResQuery pos bd ro vo ncols k).1.all Stmt.flat = true := by
  simp [osResQuery, Stmt.flat, osResChain_flat]

theorem osResSteps_flat (pp bd ro vo ncols mu : ℕ) :
    ∀ (js : List ℕ) (h hh k : ℕ), (osResSteps pp bd ro vo ncols mu js h hh k).1.all Stmt.flat = true
  | [], _, _, _ => rfl
  | j :: js, h, hh, k => by
    simp [osResSteps, osResStep, Stmt.flat, osResQuery_flat, osResSteps_flat pp bd ro vo ncols mu js]

/-! ## The loop -/

/-- **One iteration of a batches' loop at `x`**: `resBatch` queries read at `qpos·g^po·x^resBatch`,
the two-cell state at `chain·x^2` (cells `0, 1`) advanced over them by `F` into cells `2, 3`. -/
def ResIterG {α : Type} (R : QRead α) (rd : Reader) (F : E × E → α → E × E) (po : ℕ)
    (qpos chain x : E) : Prop :=
  ∃ (a : E × E) (ps : List α),
    List.Forall₂ (fun i p ↦ R.holds (qpos * gen ^ po * x ^ resBatch) i p) (List.range resBatch) ps ∧
    LoadHolds rd (chain * x ^ 2) 0 a.1 ∧ LoadHolds rd (chain * x ^ 2) 1 a.2 ∧
    LoadHolds rd (chain * x ^ 2) 2 (ps.foldl F a).1 ∧ LoadHolds rd (chain * x ^ 2) 3 (ps.foldl F a).2

/-- `ResIterG` over the queries' positions. -/
abbrev ResIterF (rd : Reader) (F : E × E → E → E × E) (po : ℕ) (qpos chain x : E) : Prop :=
  ResIterG (posRead rd) rd F po qpos chain x

/-- **One iteration of the residual loop at `x`**: `ResIterG` over the queries' positions and
folds, at the chains' step. -/
abbrev ResIter (rd : Reader) (P : E → E) (po : ℕ) (qpos chain mu x : E) : Prop :=
  ResIterG (foldRead rd) rd (resStep P mu) po qpos chain x

/-- `osBatchPow`'s digits spell `resBatch`. -/
theorem batch_digits : digitsVal (osPowDigits resBatch) 1 = resBatch := by native_decide

/-- **`osBatchPow` computes `x^resBatch`**, `x` the value `0`. -/
theorem osBatchPow_val {C : CallRel} {σ : Val} (k : ℕ) (h : AllOk C rd σ (osBatchPow k).1) :
    σ (.n (osBatchPow k).2) = σ (.n 0) ^ resBatch := by
  rw [← batch_digits]
  exact osPowSteps_val 0 (osPowDigits resBatch) 0 k 1 (pow_one _).symm h

/-- What a level's `residual_query` reads: its basis row `D` at `bd`. -/
structure ResRead (rd : Reader) (lvl : ℕ) (lv : OsLv) (bd : E) (D : ℕ → E) : Prop where
  cols : 1 ≤ lv.logCols
  D : ∀ s < lv.logCols, LoadHolds rd bd (lvl * ligColsCap + s) (D s)

/-- A level's residual product, `residual_query`'s value. -/
def resP (lv : OsLv) (D : ℕ → E) (x : E) : E :=
  residualProd (osVals lv.vanish lv.logCols) x D lv.logCols

/-- **A batches' loop's state**: from `chain[0], chain[1] = a0`, after `j ≤ n` iterations
`chain[2j]`, `chain[2j + 1]` are `F` over the first `resBatch·j` queries `It` in memory. -/
theorem resChainG {α : Type} {R : QRead α} {F : E × E → α → E × E} {po : ℕ} {qpos chain : E} {n : ℕ}
    {It : ℕ → α} {a0 : E × E} (hP : ∀ i < resBatch * n, R.holds qpos (po + i) (It i))
    (h0 : LoadHolds rd chain 0 a0.1) (h1 : LoadHolds rd chain 1 a0.2)
    (hit : ∀ j < n, ResIterG R rd F po qpos chain (gen ^ j)) :
    ∀ j ≤ n, LoadHolds rd chain (2 * j) (((List.range (resBatch * j)).map It).foldl F a0).1 ∧
      LoadHolds rd chain (2 * j + 1) (((List.range (resBatch * j)).map It).foldl F a0).2 := by
  intro j
  induction j with
  | zero => intro _; simpa using ⟨h0, h1⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, ps, hps, la, lb, lc, ld⟩ := hit j (by omega)
    obtain ⟨i0, i1⟩ := ih (by omega)
    have hx : (gen ^ j) ^ resBatch = gen ^ (resBatch * j) := by rw [← pow_mul, Nat.mul_comm]
    have hx2 : (gen ^ j) ^ 2 = gen ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm]
    rw [hx2, loadHolds_mul_gen_pow] at la lb lc ld
    have ea : a = ((List.range (resBatch * j)).map It).foldl F a0 :=
      Prod.ext (loadHolds_unique la (by simpa using i0)) (loadHolds_unique lb (by simpa using i1))
    have hg : ∀ i < resBatch, R.holds (qpos * gen ^ po * (gen ^ j) ^ resBatch) i
        (It (resBatch * j + i)) := fun i hi ↦ by
      rw [hx, mul_assoc, ← pow_add, R.shift, Nat.add_assoc]
      refine hP _ (lt_of_lt_of_le (Nat.add_lt_add_left hi _) ?_)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hj
    rw [ea, R.eq_map hps hg, ← List.foldl_append] at lc ld
    rw [show resBatch * (j + 1) = resBatch * j + resBatch by ring, List.range_add, List.map_append,
      List.map_map]
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring]; exact lc
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]; exact ld

/-! ## The loops' frames -/

theorem params_getD {σ : Val} {np : ℕ} {l : List E} (hp : (osParams np).map σ = l) {i : ℕ}
    (hi : i < np) : σ (.n i) = l.getD i 0 := by
  rw [← hp]
  simp [osParams, List.getD_eq_getElem?_getD, hi]

theorem params_tail {σ : Val} {np : ℕ} {a : E} {l : List E} (hp : (osParams np).map σ = a :: l) :
    ((List.range (np - 1)).map fun i ↦ V.n (i + 1)).map σ = l := by
  cases np with
  | zero => simp [osParams] at hp
  | succ m =>
    simp only [osParams, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq] at hp
    rw [Nat.add_sub_cancel, List.map_map, ← hp.2]
    rfl

/-- A batches' loop's body before its tail, at `np` parameters, its steps `st` (`resLoop1Body`). -/
def res1A (np : ℕ) (st : List Stmt × ℕ × ℕ × ℕ) : List Stmt :=
  (osBatchPow np).1 ⧺ [osMul (np + batchLen) 2 (osBatchPow np).2, osMul (np + batchLen + 1) 3 0,
    osMul (np + batchLen + 2) (np + batchLen + 1) 0, osLd (np + batchLen + 3) (np + batchLen + 2) 0,
    osLd (np + batchLen + 4) (np + batchLen + 2) 1] ⧺ st.1 ⧺
    [osLd st.2.1 (np + batchLen + 2) 2, osLd st.2.2.1 (np + batchLen + 2) 3]

theorem resLoop1Body_split (np : ℕ) (st : List Stmt × ℕ × ℕ × ℕ) (name : FnId) :
    resLoop1Body np st name =
      (res1A np st ++ osLoopTailA st.2.2.2) ⧺
        [.callIf (.n (st.2.2.2 + 2)) name (.n (st.2.2.2 + 4) :: (List.range (np - 1)).map fun i ↦ .n (i + 1)),
          .ret []] := by
  simp only [resLoop1Body, res1A, osLoopTail_split, List.append_assoc]

/-- **An iteration of a batches' loop at `x`**: its steps advance the state `chain[x]` over the
batch's queries by `F` (`hst`), so the iteration is `ResIterG`, the loop continuing at `x·g`. -/
theorem res1_stepG {α : Type} {R : QRead α} {C : CallRel} {F : E × E → α → E × E} {np : ℕ}
    {st : List Stmt × ℕ × ℕ × ℕ} (σ : Val) (x N pos chain : E) (rest : List E)
    (hp : (osParams np).map σ = x :: N :: pos :: chain :: rest)
    (hst : AllOk C rd σ st.1 → ∃ ps, List.Forall₂ (fun j p ↦ R.holds (σ (.n (np + batchLen))) j p)
      (List.range resBatch) ps ∧
      (σ (.n st.2.1), σ (.n st.2.2.1)) = ps.foldl F (σ (.n (np + batchLen + 3)), σ (.n (np + batchLen + 4))))
    (hA : AllOk C rd σ (res1A np st ++ osLoopTailA st.2.2.2)) :
    ResIterG R rd F 0 pos chain x ∧ σ (.n (st.2.2.2 + 2)) = x * gen + N ∧
      (.n (st.2.2.2 + 4) :: (List.range (np - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: N :: pos :: chain :: rest := by
  have hnp : 4 ≤ np := by
    have := congrArg List.length hp
    simp only [osParams, List.length_map, List.length_range, List.length_cons] at this
    omega
  have h0 := params_getD hp (i := 0) (by omega)
  have h1 := params_getD hp (i := 1) (by omega)
  have h2 := params_getD hp (i := 2) (by omega)
  have h3 := params_getD hp (i := 3) (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · unfold res1A at hA
    simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      osMul, osLd] at hA
    obtain ⟨⟨⟨hpw, m3, m4, m5, l6, l7⟩, hst'⟩, s1, s2⟩ := hA
    have hP : σ (.n (np + batchLen)) = pos * gen ^ 0 * x ^ resBatch := by
      rw [m3, osBatchPow_val _ hpw, h0, h2, pow_zero, mul_one]
    have hC : σ (.n (np + batchLen + 2)) = chain * x ^ 2 := by rw [m5, m4, h3, h0]; ring
    obtain ⟨ps, hF, hv⟩ := hst hst'
    rw [hP] at hF
    rw [hC] at l6 l7 s1 s2
    refine ⟨(σ (.n (np + batchLen + 3)), σ (.n (np + batchLen + 4))), ps, hF, l6, l7, ?_, ?_⟩
    · rw [← hv]; exact s1
    · rw [← hv]; exact s2
  · rw [List.map_cons, t4, h0, params_tail hp]

/-- A rest's loop's body before its tail, at `np` parameters, its block `blk` (`resLoop2Body`). -/
def res2A (np : ℕ) (blk : List Stmt) : List Stmt :=
  [osMul np 2 0, osMul (np + 1) np 0, osMul (np + 2) 3 0, osLd (np + 3) (np + 2) 0] ⧺ blk

theorem resLoop2Body_split (np : ℕ) (blk : List Stmt) (e : ℕ) (name : FnId) :
    resLoop2Body np blk e name =
      (res2A np blk ++ osLoopTailA e) ⧺
        [.callIf (.n (e + 2)) name (.n (e + 4) :: (List.range (np - 1)).map fun i ↦ .n (i + 1)), .ret []] := by
  simp only [resLoop2Body, res2A, osLoopTail_split, List.append_assoc]

/-- **One iteration of a rest's loop at `x`**: the query at `tail·x`, the state at `rest·x^2`
(cells `0, 1`) advanced over it by `F` into cells `2, 3`. -/
def RestIterG {α : Type} (R : QRead α) (rd : Reader) (F : E × E → α → E × E) (tail rest x : E) : Prop :=
  ∃ (a : E × E) (p : α), R.holds (tail * x) 0 p ∧
    LoadHolds rd (rest * x ^ 2) 0 a.1 ∧ LoadHolds rd (rest * x ^ 2) 1 a.2 ∧
    LoadHolds rd (rest * x ^ 2) 2 (F a p).1 ∧ LoadHolds rd (rest * x ^ 2) 3 (F a p).2

/-- `RestIterG` over the queries' positions. -/
abbrev RestIterF (rd : Reader) (F : E × E → E → E × E) (tail rest x : E) : Prop :=
  RestIterG (posRead rd) rd F tail rest x

/-- **One iteration of the rest's loop at `x`**: `RestIterG` over the queries' positions and folds,
at the chains' step. -/
abbrev RestIter (rd : Reader) (P : E → E) (tail rest mu x : E) : Prop :=
  RestIterG (foldRead rd) rd (resStep P mu) tail rest x

/-- **An iteration of a rest's loop at `x`**: its block reads the query at value `np + 2`, whose
position is value `np + 3`, and advances the state at `rest·x^2` (value `np + 1`) over it by `F`
(`hblk`), so the iteration is `RestIterG`, the loop continuing at `x·g`. -/
theorem res2_stepG {α : Type} {R : QRead α} {C : CallRel} {F : E × E → α → E × E} {np : ℕ}
    {blk : List Stmt} {e : ℕ} (σ : Val) (x N rest tail : E) (more : List E)
    (hp : (osParams np).map σ = x :: N :: rest :: tail :: more)
    (hblk : LoadHolds rd (σ (.n (np + 2))) 0 (σ (.n (np + 3))) → AllOk C rd σ blk →
      ∃ (s : E × E) (p : α), R.holds (σ (.n (np + 2))) 0 p ∧
        LoadHolds rd (σ (.n (np + 1))) 0 s.1 ∧ LoadHolds rd (σ (.n (np + 1))) 1 s.2 ∧
        LoadHolds rd (σ (.n (np + 1))) 2 (F s p).1 ∧ LoadHolds rd (σ (.n (np + 1))) 3 (F s p).2)
    (hA : AllOk C rd σ (res2A np blk ++ osLoopTailA e)) :
    RestIterG R rd F tail rest x ∧ σ (.n (e + 2)) = x * gen + N ∧
      (.n (e + 4) :: (List.range (np - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: N :: rest :: tail :: more := by
  have hnp : 4 ≤ np := by
    have := congrArg List.length hp
    simp only [osParams, List.length_map, List.length_range, List.length_cons] at this
    omega
  have h0 := params_getD hp (i := 0) (by omega)
  have h1 := params_getD hp (i := 1) (by omega)
  have h2 := params_getD hp (i := 2) (by omega)
  have h3 := params_getD hp (i := 3) (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · unfold res2A at hA
    simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      osMul, osLd] at hA
    obtain ⟨⟨m0, m1, m2, l3⟩, hb⟩ := hA
    have hT' : σ (.n (np + 2)) = tail * x := by rw [m2, h3, h0]
    have hRx : σ (.n (np + 1)) = rest * x ^ 2 := by rw [m1, m0, h2, h0]; ring
    obtain ⟨s', p, lp, la, lb, lc, ld⟩ := hblk l3 hb
    rw [hT'] at lp
    rw [hRx] at la lb lc ld
    exact ⟨s', p, lp, la, lb, lc, ld⟩
  · rw [List.map_cons, t4, h0, params_tail hp]

/-- **A rest's loop's state**: from `rest[0], rest[1] = a`, after `j ≤ n` iterations `rest[2j]`,
`rest[2j + 1]` are `F` from `a` over the queries `Pos 0 .. Pos (j - 1)` at `tail`. -/
theorem restChainG {α : Type} {R : QRead α} {F : E × E → α → E × E} {tail rest : E} {n : ℕ}
    {Pos : ℕ → α} {a : E × E} (hP : ∀ i < n, R.holds tail i (Pos i))
    (h0 : LoadHolds rd rest 0 a.1) (h1 : LoadHolds rd rest 1 a.2)
    (hit : ∀ j < n, RestIterG R rd F tail rest (gen ^ j)) :
    ∀ j ≤ n, LoadHolds rd rest (2 * j) (((List.range j).map Pos).foldl F a).1 ∧
      LoadHolds rd rest (2 * j + 1) (((List.range j).map Pos).foldl F a).2 := by
  intro j
  induction j with
  | zero => intro _; simpa using ⟨h0, h1⟩
  | succ j ih =>
    intro hj
    obtain ⟨b, p, lp, la, lb, lc, ld⟩ := hit j (by omega)
    obtain ⟨i0, i1⟩ := ih (by omega)
    have hx2 : (gen ^ j) ^ 2 = gen ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm]
    rw [hx2, loadHolds_mul_gen_pow] at la lb lc ld
    rw [R.shift, Nat.add_zero] at lp
    have eb : b = ((List.range j).map Pos).foldl F a :=
      Prod.ext (loadHolds_unique la (by simpa using i0)) (loadHolds_unique lb (by simpa using i1))
    have ep : p = Pos j := R.unique lp (hP j (by omega))
    rw [eb, ep] at lc ld
    rw [List.range_succ, List.map_append, List.foldl_append]
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring]; simpa using lc
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]; simpa using ld

theorem resBodyA_flat (np : ℕ) (z : Stmt) (hz : Stmt.flat z = true) (l1 l2 : FnId) :
    (resBodyA np z l1 l2).all Stmt.flat = true := by
  simp only [resBodyA, List.all_append, List.all_cons, hz, Bool.true_and]
  simp [osLoopCallR, Stmt.flat, osPowSteps_flat]

/-- The loop entry `osLoopCallR name 0 nv args k` holds at `σ nv = g^n`: the loop's relation at
`[1, g^n] ++ args`, behind its guard. -/
theorem osLoopCallR0_val {C : CallRel} {σ : Val} {name : FnId} {nv : ℕ} {n : ℕ} {args : List ℕ} {k : ℕ}
    (hn : σ (.n nv) = gen ^ n) (h : AllOk C rd σ (osLoopCallR name 0 nv args k)) :
    1 + gen ^ n ≠ 0 → C name (1 :: gen ^ n :: args.map (σ ∘ V.n)) [] := by
  simp only [osLoopCallR, allOk_cons, allOk_nil, and_true, osCst, osAdd, StmtOk, List.map_cons,
    Atom.Holds] at h
  obtain ⟨g0, gsum, g3, -, hcall⟩ := h
  have hg0 : gw 0 = 1 := by rw [gw_eq (by native_decide), pow_zero]
  intro hne
  have := hcall (by rw [gsum, g0, hn, hg0]; exact hne)
  rw [g3, hn, hg0] at this
  simpa [List.map_map] using this

/-- The loops' scalar arguments of `resBodyA np`: the body's values `1 .. np - 3`. -/
def resArgs (σ : Val) (np : ℕ) : List E := (List.range (np - 3)).map fun i ↦ σ (.n (i + 1))

/-- **`resBodyA np`, soundly**: at `g^(q / resBatch)`, `g^(q % resBatch)` (values `np - 2`,
`np - 1`), its loops advancing the state by `F` (`hl1`, `hl2`) over the `q` queries at value `0`,
from `0` and value `np + 6`: the first value returned at `resEnd np`, and the second at cell `1`
of the value before. -/
theorem resBodyG_sound {α : Type} {R : QRead α} {np : ℕ} {z : Stmt} {l1 l2 : FnId}
    {F : E × E → α → E × E} {σ : Val} {q : ℕ} {Pos : ℕ → α} (hnp : 3 ≤ np)
    (hq8 : resBatch ≤ q) (hqo : q < ordG)
    (h4 : σ (.n (np - 2)) = gen ^ (q / resBatch)) (h5 : σ (.n (np - 1)) = gen ^ (q % resBatch))
    (hPos : ∀ i < q, R.holds (σ (.n 0)) i (Pos i))
    (hl1 : ∀ n, 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l1 (1 :: gen ^ n :: σ (.n 0) :: σ (.n (np + 4)) :: resArgs σ np) []) →
      ∀ j < n, ResIterG R rd F 0 (σ (.n 0)) (σ (.n (np + 4))) (gen ^ j))
    (hl2 : ∀ n (rest tail : E), 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l2 (1 :: gen ^ n :: rest :: tail :: resArgs σ np) []) →
      ∀ j < n, RestIterG R rd F tail rest (gen ^ j))
    (hok : AllOk (P.Rel rd) rd σ (resBodyA np z l1 l2)) :
    σ (.n (resEnd np)) = (((List.range q).map Pos).foldl F (0, σ (.n (np + 6)))).1 ∧
      LoadHolds rd (σ (.n (resEnd np - 1))) 1 (((List.range q).map Pos).foldl F (0, σ (.n (np + 6)))).2 := by
  set nb := q / resBatch with hnb
  set r := q % resBatch with hr
  have hnb0 : 0 < nb := Nat.div_pos hq8 (by native_decide)
  have hnbo : nb < ordG := lt_of_le_of_lt (Nat.div_le_self _ _) hqo
  have hr8 : r < resBatch := Nat.mod_lt _ (by native_decide)
  have hro : r < ordG := lt_of_lt_of_le hr8 (by unfold ordG; norm_num)
  have hPos' : ∀ i < resBatch * nb, R.holds (σ (.n 0)) (0 + i) (Pos i) := by
    intro i hi; rw [Nat.zero_add]; exact hPos i (lt_of_lt_of_le hi (Nat.mul_div_le q resBatch))
  have hargs : ∀ a b : ℕ, (a :: b :: (List.range (np - 3)).map (· + 1)).map (σ ∘ V.n) =
      σ (.n a) :: σ (.n b) :: resArgs σ np := fun a b ↦ by
    simp [resArgs, List.map_map, Function.comp_def]
  simp only [resBodyA, allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨hA, hL1⟩, hM⟩, hpwo⟩, hT⟩, hL2⟩, hE⟩ := hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, holds_load, holds_mul,
    osCst, osLd, osMul] at hA hM hT hE
  obtain ⟨-, -, -, -, -, c11, z0, -, z1⟩ := hA
  rw [c11, word_zero] at z0
  -- the batches
  have hit := hl1 nb hnb0 hnbo (fun hne ↦ by rw [← hargs]; exact osLoopCallR0_val h4 hL1 hne)
  obtain ⟨e0, e1⟩ := resChainG (a0 := (0, σ (.n (np + 6)))) hPos' z0 z1 hit nb le_rfl
  -- the rest
  obtain ⟨m16, m17⟩ := hM
  have h17 : σ (.n (np + 11)) = σ (.n (np + 4)) * gen ^ (2 * nb) := by
    rw [m17, m16, h4, ← pow_add]; ring_nf
  have hpow := osPowSteps_val (rd := rd) (np - 2) (osPowDigits resBatch) (np - 2) (np + 12) 1
    (by rw [pow_one]) hpwo
  rw [batch_digits] at hpow
  have htail : σ (.n (np + 12 + osPowLen resBatch)) = σ (.n 0) * gen ^ (resBatch * nb) := by
    rw [hT, hpow, h4, ← pow_mul, Nat.mul_comm nb]
  have hq : resBatch * nb + r = q := by rw [hnb, hr]; exact Nat.div_add_mod q resBatch
  have hPt : ∀ i < r, R.holds (σ (.n (np + 12 + osPowLen resBatch))) i (Pos (resBatch * nb + i)) := by
    intro i hi
    rw [htail, R.shift]
    exact hPos _ (by omega)
  set a8 := ((List.range (resBatch * nb)).map Pos).foldl F (0, σ (.n (np + 6))) with ha8
  have s0 : LoadHolds rd (σ (.n (np + 11))) 0 a8.1 := by rw [h17, loadHolds_mul_gen_pow]; simpa using e0
  have s1 : LoadHolds rd (σ (.n (np + 11))) 1 a8.2 := by rw [h17, loadHolds_mul_gen_pow]; simpa using e1
  have hit2 : ∀ j < r, RestIterG R rd F (σ (.n (np + 12 + osPowLen resBatch))) (σ (.n (np + 11))) (gen ^ j) :=
    fun j hj ↦ hl2 r _ _ (by omega) hro (fun hne ↦ by rw [← hargs]; exact osLoopCallR0_val h5 hL2 hne) j hj
  obtain ⟨f0, f1⟩ := restChainG (Pos := fun i ↦ Pos (resBatch * nb + i)) hPt s0 s1 hit2 r le_rfl
  obtain ⟨m25, m26, r27⟩ := hE
  have h26 : σ (.n (np + 12 + osPowLen resBatch + 5)) = σ (.n (np + 11)) * gen ^ (2 * r) := by
    rw [m26, m25, h5, ← pow_add]; ring_nf
  have hfold : ((List.range q).map Pos).foldl F (0, σ (.n (np + 6))) =
      ((List.range r).map fun i ↦ Pos (resBatch * nb + i)).foldl F a8 := by
    rw [ha8, ← List.foldl_append, ← hq, List.range_add, List.map_append, List.map_map]
    rfl
  rw [h26, loadHolds_mul_gen_pow] at r27
  rw [show resEnd np - 1 = np + 12 + osPowLen resBatch + 5 by simp only [resEnd]; omega, hfold, h26,
    loadHolds_mul_gen_pow]
  exact ⟨loadHolds_unique r27 (by simpa using f0), by simpa using f1⟩

end
end LeanVM.Guest.B1.Whir
