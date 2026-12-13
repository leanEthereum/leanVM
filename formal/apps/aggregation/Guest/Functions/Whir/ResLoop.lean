/-
  Guest.Functions.Whir.ResLoop

  The residual loop of `open_stacked` (`resBatch` queries' `residual_query` an iteration, two chains
  by `μ = 1/λ`), soundly.
-/

module

public import Guest.Functions.Whir.Loops
public import Guest.Functions.Whir.ResQuery
public import Guest.QueryRecord
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The residual loop

A residual step (`osResStep`) reads a query's position `p` and its row's fold `f` and runs
`h ← (h + P(p))·μ`, `hh ← (hh + H(p) + f)·μ`, `P` the level's `residual_query` product and `H` its
high part's share: `osResSteps_val`, the chains `resFold` over the queries read. A loop reads a
query through a `QRead` (`posRead`: its position; `foldRead`: its position and its fold). At
`x = g^j` a batches' loop's iteration reads the queries `bj .. bj + b - 1` at `qpos·g^po·x^b`
(`b = resBatch`), `h, hh = chain[2j], chain[2j + 1]`, and stores `chain[2j + 2], chain[2j + 3]`
(`ResIterG`). `resChainG`: from `chain[0], chain[1]`, `chain[2j], chain[2j + 1]` are the chains over
the first `bj` queries. `chain_mul_pow`: `λ^n` times a chain from `0` is `Σ_k λ^k d_k`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier Common.Parameters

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
`hh ← (hh + H(p) + f)·μ`. -/
def resStep (P H : E → E) (mu : E) (a : E × E) (q : E × E) : E × E :=
  ((a.1 + P q.1) * mu, (a.2 + H q.1 + q.2) * mu)

/-- The two chains over the queries `qs` (`resStep`). -/
def resFold (P H : E → E) (mu : E) (a : E × E) (qs : List (E × E)) : E × E :=
  qs.foldl (resStep P H mu) a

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

theorem resFold_fst (P H : E → E) (mu : E) :
    ∀ (qs : List (E × E)) (a : E × E),
      (resFold P H mu a qs).1 = (qs.map Prod.fst).foldl (fun x p ↦ (x + P p) * mu) a.1
  | [], _ => rfl
  | q :: qs, a => by
    simp only [resFold, resStep, List.foldl_cons, List.map_cons] at *
    exact resFold_fst P H mu qs _

theorem resFold_snd (P H : E → E) (mu : E) :
    ∀ (qs : List (E × E)) (a : E × E),
      (resFold P H mu a qs).2 =
        (qs.map fun q ↦ H q.1 + q.2).foldl (fun x v ↦ (x + v) * mu) a.2
  | [], _ => rfl
  | q :: qs, a => by
    simp only [resFold, resStep, List.foldl_cons, List.map_cons, add_assoc] at *
    exact resFold_snd P H mu qs _

/-- **The residual steps**: each reads its query at `pp·g^j` and advances the chains. -/
theorem osResSteps_val {C : CallRel} {σ : Val} {pp bd ro hp ho vo ncols nhs hbits mu : ℕ}
    (hn : 1 ≤ ncols) (hh1 : 1 ≤ nhs) (hb3 : hbits ≤ 3) (hbn : hbits ≤ ncols + 1)
    {D : ℕ → E} {hsv : List E}
    (hD : ∀ s < ncols, LoadHolds rd (σ (.n bd)) (ro + s) (D s)) (hlen : hsv.length = nhs)
    (hload : ∀ c < nhs, LoadHolds rd (σ (.n hp)) (ho + c) (hsv.getD c 0)) :
    ∀ (js : List ℕ) (h hh k : ℕ),
      AllOk C rd σ (osResSteps pp bd ro hp ho vo ncols nhs hbits mu js h hh k).1 →
      ∃ qs : List (E × E), List.Forall₂ (fun j q ↦ (foldRead rd).holds (σ (.n pp)) j q) js qs ∧
        (σ (.n (osResSteps pp bd ro hp ho vo ncols nhs hbits mu js h hh k).2.1),
          σ (.n (osResSteps pp bd ro hp ho vo ncols nhs hbits mu js h hh k).2.2.1)) =
          resFold (fun x ↦ residualProd (osVals vo ncols) x D ncols)
            (fun x ↦ residualChain (osVals vo ncols) x ncols *
              novelSum hsv (residualChain (osVals vo ncols) x) nhs hbits)
            (σ (.n mu)) (σ (.n h), σ (.n hh)) qs
  | [], h, hh, k, _ => ⟨[], .nil, by simp [osResSteps, resFold]⟩
  | j :: js, h, hh, k, hok => by
    simp only [osResSteps, osResStep] at hok ⊢
    rw [allOk_append, allOk_append, allOk_cons] at hok
    obtain ⟨⟨⟨hl, hq⟩, hc⟩, hr⟩ := hok
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul,
      osLd, osAdd, osMul] at hl hc
    obtain ⟨p1, p2⟩ := osResQuery_val hn hh1 hb3 hbn hD hlen hload hq
    obtain ⟨qs, hF, hqs⟩ := osResSteps_val hn hh1 hb3 hbn hD hlen hload js _ _ _ hr
    obtain ⟨a1, m1, a2, lf, a3, m2⟩ := hc
    refine ⟨(σ (.n k), σ (.n ((osResQuery k bd ro hp ho vo ncols nhs hbits (k + 1)).2.2.2 + 3))) :: qs,
      .cons ⟨hl, lf⟩ hF, ?_⟩
    rw [hqs, resFold, resFold, List.foldl_cons, resStep]
    rw [m1, a1, m2, a3, a2, p1, p2]

/-! ## Flatness -/

theorem osResChain_flat (bd ro vo ncols : ℕ) : ∀ (f t ch pe : ℕ) (ws : List ℕ) (k : ℕ),
    (osResChain bd ro vo ncols f t ch pe ws k).1.all Stmt.flat = true
  | 0, _, _, _, _, _ => rfl
  | f + 1, t, ch, pe, ws, k => by
    unfold osResChain
    split_ifs <;> simp [Stmt.flat, osResChain_flat bd ro vo ncols f]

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

theorem osResQuery_flat (pos bd ro hp ho vo ncols nhs hbits k : ℕ) :
    (osResQuery pos bd ro hp ho vo ncols nhs hbits k).1.all Stmt.flat = true := by
  unfold osResQuery osNovelEval
  split_ifs <;> simp [Stmt.flat, osResChain_flat, osNovelLevels_flat]

theorem osResSteps_flat (pp bd ro hp ho vo ncols nhs hbits mu : ℕ) :
    ∀ (js : List ℕ) (h hh k : ℕ),
      (osResSteps pp bd ro hp ho vo ncols nhs hbits mu js h hh k).1.all Stmt.flat = true
  | [], _, _, _ => rfl
  | j :: js, h, hh, k => by
    simp [osResSteps, osResStep, Stmt.flat, osResQuery_flat,
      osResSteps_flat pp bd ro hp ho vo ncols nhs hbits mu js]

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
abbrev ResIter (rd : Reader) (P H : E → E) (po : ℕ) (qpos chain mu x : E) : Prop :=
  ResIterG (foldRead rd) rd (resStep P H mu) po qpos chain x

/-- `osBatchPow`'s digits spell `resBatch`. -/
theorem batch_digits : digitsVal (osPowDigits resBatch) 1 = resBatch := by decide +kernel

/-- **`osBatchPow` computes `x^resBatch`**, `x` the value `0`. -/
theorem osBatchPow_val {C : CallRel} {σ : Val} (k : ℕ) (h : AllOk C rd σ (osBatchPow k).1) :
    σ (.n (osBatchPow k).2) = σ (.n 0) ^ resBatch := by
  rw [← batch_digits]
  exact osPowSteps_val 0 (osPowDigits resBatch) 0 k 1 (pow_one _).symm h

/-- What a level's `residual_query` reads: its basis row `D` at `bd`, its high part at `hs`. -/
structure ResRead (rd : Reader) (lvl : ℕ) (lv : OsLv) (bd hs : E) (D : ℕ → E) (hsv : List E) :
    Prop where
  cols : 1 ≤ lv.logCols
  nhs : 1 ≤ lv.folds
  b3 : lv.highBits ≤ 3
  bn : lv.highBits ≤ lv.logCols + 1
  D : ∀ s < lv.logCols, LoadHolds rd bd (lvl * ligColsCap + s) (D s)
  len : hsv.length = lv.folds
  hs : ∀ c < lv.folds, LoadHolds rd hs (lvl * hsStride + c) (hsv.getD c 0)

/-- A level's residual product, `residual_query`'s first value. -/
def resP (lv : OsLv) (D : ℕ → E) (x : E) : E :=
  residualProd (osVals lv.vanish lv.logCols) x D lv.logCols

/-- A level's high share, `residual_query`'s second value. -/
def resH (lv : OsLv) (hsv : List E) (x : E) : E :=
  residualChain (osVals lv.vanish lv.logCols) x lv.logCols *
    novelSum hsv (residualChain (osVals lv.vanish lv.logCols) x) lv.folds lv.highBits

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

end
end LeanVM.Guest.Functions.Whir
