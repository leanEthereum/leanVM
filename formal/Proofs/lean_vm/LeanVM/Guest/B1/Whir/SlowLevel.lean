/-
  LeanVM.Guest.B1.Whir.SlowLevel

  B1 for `level_residual_slow`, `level_residual_sum` and its loops: a level's unfactored residual sum,
  `0` at a zero flag.
-/

module

public import LeanVM.Guest.B1.Whir.SlowT
public import LeanVM.Guest.B1.Whir.ResQuery
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.B1.Whir.ResLoop
import Mathlib.Tactic.Ring

/-!
## B1 for `residual_query_slow`: a query's unfactored weight on a level with a zero challenge.
-/

/-!
# `residual_query_slow`

`residual_query_slow__L{pre}_L{yr}_L{vo}(x, fold_cs, tail_cs)` walks the chain
`chain_0 = x`, `chain_(t+1) = chain_t·(chain_t + VALS[vo + t])` over `t < n = pre + yr`, and multiplies
the factors `1 + c_t + c_t·INVS[vo + t]·chain_t`, the challenge `c_t` read at `fold_cs·g^t` below
`pre`, else at `tail_cs·g^(t - pre)`. Its body is `rqsBody pre yr vo`: coordinate `0` first, its
inverse `1` folded away (`rqsHead`), then a block of eleven values a coordinate (`rqsStep`, values
from `11 t`), the product copied and returned. `rqs_sound`: a function of that body returns
the product of the factors (`rqsFac`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

theorem rqsSteps_flat (pre vo : ℕ) : ∀ t f, (rqsSteps pre vo t f).all Stmt.flat = true
  | _, 0 => rfl
  | t, f + 1 => by
    rw [rqsSteps, List.all_append, rqsSteps_flat pre vo (t + 1) f, Bool.and_true]
    rfl

theorem rqsPre_flat (pre yr vo : ℕ) : (rqsPre pre yr vo).all Stmt.flat = true := by
  rw [rqsPre, List.all_append, List.all_append, rqsSteps_flat]
  rfl

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- Coordinate `t`'s factor. -/
abbrev rqsFac (vo n : ℕ) (cs : ℕ → E) (x : E) (t : ℕ) : E :=
  1 + cs t + cs t * word (vanishInv (vo + t)) 0 * residualChain (osVals vo n) x t

/-- The challenge of coordinate `t`, read where the body reads it. -/
theorem rqs_load {pre yr t : ℕ} {fc tc : E} {cs : ℕ → E} (ht : t < pre + yr)
    (hf : ∀ t < pre, LoadHolds rd fc t (cs t)) (hy : ∀ j < yr, LoadHolds rd tc j (cs (pre + j)))
    {w : E} (h : LoadHolds rd (if t < pre then fc else tc) (if t < pre then t else t - pre) w) :
    w = cs t := by
  by_cases hp : t < pre
  · simp only [hp, ↓reduceIte] at h
    exact loadHolds_unique h (hf t hp)
  · simp only [hp, ↓reduceIte] at h
    have := hy (t - pre) (by omega)
    rw [show pre + (t - pre) = t by omega] at this
    exact loadHolds_unique h this

/-- **The coordinates' blocks**: from coordinate `t ≥ 1` with `f` left, the product so far at
`11 t - 4` and the chain at `11 t - 1`, the product over every coordinate is at `11 n - 4`. -/
theorem rqsSteps_sound {pre yr vo : ℕ} {x fc tc : E} {cs : ℕ → E}
    (h1 : σ (.n 1) = fc) (h2 : σ (.n 2) = tc)
    (hf : ∀ t < pre, LoadHolds rd fc t (cs t)) (hy : ∀ j < yr, LoadHolds rd tc j (cs (pre + j))) :
    ∀ (f t : ℕ), 1 ≤ t → t + f = pre + yr →
      σ (.n (11 * t - 4)) = ∏ s ∈ Finset.range t, rqsFac vo (pre + yr) cs x s →
      σ (.n (11 * t - 1)) = residualChain (osVals vo (pre + yr)) x t →
      AllOk C rd σ (rqsSteps pre vo t f) →
      σ (.n (11 * (pre + yr) - 4)) = ∏ s ∈ Finset.range (pre + yr), rqsFac vo (pre + yr) cs x s
  | 0, t, _, htf, hp, _, _ => by
    obtain rfl : t = pre + yr := by omega
    exact hp
  | f + 1, t, ht, htf, hp, hc, hok => by
    rw [rqsSteps, allOk_append] at hok
    obtain ⟨hs, hr⟩ := hok
    simp only [rqsStep, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at hs
    obtain ⟨l0, c1, a2, c3, m4, m5, a6, m7, c8, a9, m10⟩ := hs
    have hld : LoadHolds rd (if t < pre then fc else tc) (if t < pre then t else t - pre)
        (σ (.n (11 * t))) := by
      by_cases hpt : t < pre
      · simp only [hpt, ↓reduceIte] at l0 ⊢; rwa [h1] at l0
      · simp only [hpt, ↓reduceIte] at l0 ⊢; rwa [h2] at l0
    have hcs := rqs_load (by omega) hf hy hld
    refine rqsSteps_sound h1 h2 hf hy f (t + 1) (by omega) (by omega) ?_ ?_ hr
    · rw [show 11 * (t + 1) - 4 = 11 * t + 7 by omega, m7, a6, m5, m4, a2, c1, c3, hcs, hp, hc,
        Finset.prod_range_succ, word_one]
    · rw [show 11 * (t + 1) - 1 = 11 * t + 10 by omega, m10, a9, c8, hc, residualChain,
        osVals_getD (by omega)]

/-- **`residual_query_slow`'s body returns `slowQuery`** at the challenges it reads, its first
coordinate's inverse `1` (`slowQuery` of `SlowSpec.lean` is this product, by `rfl`). -/
theorem rqs_sound {pre yr vo : ℕ} {f : Fn} (hpre : 1 ≤ pre) (hinv : vanishInv vo = 1)
    (hpar : f.params = [.n 0, .n 1, .n 2]) (hb : f.body = rqsBody pre yr vo)
    {x fc tc : E} {rets : List E} (h : f.Sem C rd [x, fc, tc] rets) {cs : ℕ → E}
    (hf : ∀ t < pre, LoadHolds rd fc t (cs t)) (hy : ∀ j < yr, LoadHolds rd tc j (cs (pre + j))) :
    rets = [∏ t ∈ Finset.range (pre + yr), rqsFac vo (pre + yr) cs x t] := by
  obtain ⟨σ, hp, hh⟩ := h
  rw [hpar] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  rw [hb, rqsBody, holdsList_flat_ret _ (rqsPre_flat pre yr vo)] at hh
  obtain ⟨hok, hret⟩ := hh
  rw [rqsPre, allOk_append, allOk_append] at hok
  obtain ⟨⟨hh0, hst⟩, hcp⟩ := hok
  simp only [rqsHead, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at hh0
  obtain ⟨l3, c4, a5, m6, a7, c8, a9, m10⟩ := hh0
  rw [h1] at l3
  have hc0 : σ (.n 3) = cs 0 := loadHolds_unique l3 (hf 0 hpre)
  simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at hcp
  have hprod := rqsSteps_sound (vo := vo) (x := x) h1 h2 hf hy (pre + yr - 1) 1 le_rfl (by omega)
    (by
      rw [show 11 * 1 - 4 = 7 by rfl, a7, a5, m6, c4, hc0, h0, Finset.prod_range_one]
      simp only [rqsFac, residualChain, Nat.add_zero, hinv, word_one, mul_one])
    (by
      rw [show 11 * 1 - 1 = 10 by rfl, m10, a9, c8, h0, residualChain, residualChain,
        osVals_getD (by omega), Nat.add_zero]) hst
  simp only [List.map_cons, List.map_nil] at hret
  rw [← hret, hcp, hprod]

end
end LeanVM.Guest.B1.Whir

/-!
# `level_residual_slow`

`level_residual_slow__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, z, g^b, g^r)` returns `z` at `z = 0`, else
`level_residual_sum__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, g^b, g^r)`, which walks the `Q = resBatch·b + r`
queries as `level_residual` does (`resBodyA`, `ResLoop.lean`), its two-cell state `(acc, pw)` from `(0, λ²)` advanced
by `acc ← acc + pw·w_k`, `pw ← pw·λ` (`lrsStep`), `w_k` the query weight `residual_query_slow` returns at
`positions[k]`, and returns the sum. Their bodies are `lrsBody sum`, `lsumBody l1 l2`, `lrsLoop1Body rq l1` and
`lrsLoop2Body rq l2` (`Whir/SlowT.lean`).

* `lrsSteps_val`: the batches' loop's steps advance the state by `lrsStep`;
* `lrsLoop1_sound`, `lrsLoop2_sound`: the loops' iterations (`ResIterF`, `RestIterF`, `ResLoop.lean`);
* `lsum_sound`: the sum returns `λ²·Σ_{k<Q} λ^k·w_k` (`lrsAcc`), by `resBodyG_sound`;
* `lrs_sound`: `level_residual_slow` returns `slowVal`: `0` at `z = 0`, else the sum.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol.Verifier

@[expose] public section

/-- What `residual_query_slow` at `rq` returns, as its callers read it. -/
def RqOk (C : CallRel) (rq : FnId) (n vo : ℕ) (fc tc : E) (cs : ℕ → E) : Prop :=
  ∀ x r, C rq [x, fc, tc] [r] → r = ∏ t ∈ Finset.range n, rqsFac vo n cs x t

/-- A query's weight, `residual_query_slow`'s product at `x`. -/
def rqsW (n vo : ℕ) (cs : ℕ → E) (x : E) : E := ∏ t ∈ Finset.range n, rqsFac vo n cs x t

/-- The sum's step at the position `p`: `acc ← acc + pw·w(p)`, `pw ← pw·λ`. -/
def lrsStep (w : E → E) (lam : E) (a : E × E) (p : E) : E × E := (a.1 + a.2 * w p, a.2 * lam)

variable {P : Program} {rd : Reader}

/-- **The batches' loop's steps**: from `acc`, `pw` at `a`, `p`, each step's position read at `y` and its weight
returned by `rq` (`RqOk`): the state advanced over the positions by `lrsStep`, `λ` at `6`. -/
theorem lrsSteps_val {C : CallRel} {σ : Val} {rq : FnId} {y n vo : ℕ} {cs : ℕ → E}
    (hrq : RqOk C rq n vo (σ (.n 4)) (σ (.n 5)) cs) :
    ∀ (js : List ℕ) (a p k : ℕ), AllOk C rd σ (lrsSteps rq y js a p k).1 →
      ∃ ps : List E, List.Forall₂ (fun j x ↦ LoadHolds rd (σ (.n y)) j x) js ps ∧
        (σ (.n (lrsSteps rq y js a p k).2.1), σ (.n (lrsSteps rq y js a p k).2.2.1)) =
          ps.foldl (lrsStep (rqsW n vo cs) (σ (.n 6))) (σ (.n a), σ (.n p))
  | [], _, _, _, _ => ⟨[], .nil, by simp [lrsSteps]⟩
  | j :: js, a, p, k, hok => by
    simp only [lrsSteps] at hok ⊢
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append] at hok
    simp only [allOk_cons] at hok
    obtain ⟨hl, hc, hm, ha, hm2, hr⟩ := hok
    simp only [stmtOk_atom, holds_load, holds_add, holds_mul, osLd, osAdd, osMul] at hl hm ha hm2
    rw [stmtOk_call] at hc
    simp only [List.map_cons, List.map_nil] at hc
    have hw := hrq _ _ hc
    obtain ⟨ps, hF, hps⟩ := lrsSteps_val hrq js _ _ _ hr
    refine ⟨σ (.n k) :: ps, .cons hl hF, ?_⟩
    rw [hps, List.foldl_cons]
    congr 1
    simp only [lrsStep, Prod.mk.injEq]
    exact ⟨by rw [ha, hm, hw]; rfl, by rw [hm2]⟩

theorem lrsSteps_flat (rq : FnId) (y : ℕ) :
    ∀ (js : List ℕ) (a p k : ℕ), (lrsSteps rq y js a p k).1.all Stmt.flat = true
  | [], _, _, _ => rfl
  | j :: js, a, p, k => by simp [lrsSteps, Stmt.flat, osLd, osMul, osAdd, lrsSteps_flat rq y js]

/-- **The batches' loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`, its `residual_query_slow`
returning the query weight. -/
theorem lrsLoop1_sound {rq name : FnId} (hl : FnIsP P name (osParams 7) (lrsLoop1Body rq name)) {n vo m : ℕ}
    {cs : ℕ → E} (hn0 : 0 < n) (hn : n < ordG) (pos st fc tc lam : E) (hrq : RqOk (P.Rel rd) rq m vo fc tc cs)
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, pos, st, fc, tc, lam] []) :
    ∀ j < n, ResIterF rd (lrsStep (rqsW m vo cs) lam) 0 pos st (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrsLoop1Body, resLoop1Body_split] at hb
  have hflat : (res1A 7 (lrsSteps rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3) (7 + batchLen + 4)
      (7 + batchLen + 5)) ++ osLoopTailA (lrsSteps rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3)
      (7 + batchLen + 4) (7 + batchLen + 5)).2.2.2).all Stmt.flat = true := by
    simp [res1A, osBatchPow, osPowSteps_flat, Stmt.flat, osLoopTailA, lrsSteps_flat]
  refine loop_guarded (rest := [pos, st, fc, tc, lam]) hn0 hn rfl (loop_sound_flat hf hflat hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  have hp' := hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp'
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := hp'
  refine res1_stepG (R := posRead rd) σ x (gen ^ n) pos st [fc, tc, lam] hp (fun hst ↦ ?_) hA
  rw [← h4, ← h5] at hrq
  obtain ⟨ps, hF, hv⟩ := lrsSteps_val hrq _ _ _ _ hst
  exact ⟨ps, hF, by rw [hv, h6]⟩

/-- **The rest's loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`. -/
theorem lrsLoop2_sound {rq name : FnId} (hl : FnIsP P name (osParams 7) (lrsLoop2Body rq name)) {n vo m : ℕ}
    {cs : ℕ → E} (hn0 : 0 < n) (hn : n < ordG) (rest tail fc tc lam : E) (hrq : RqOk (P.Rel rd) rq m vo fc tc cs)
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, rest, tail, fc, tc, lam] []) :
    ∀ j < n, RestIterF rd (lrsStep (rqsW m vo cs) lam) tail rest (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrsLoop2Body, resLoop2Body_split] at hb
  have hflat : (res2A 7 (lrsBlk2 rq) ++ osLoopTailA 18).all Stmt.flat = true := by
    simp [res2A, lrsBlk2, osLoopTailA, Stmt.flat]
  refine loop_guarded (rest := [rest, tail, fc, tc, lam]) hn0 hn rfl (loop_sound_flat hf hflat hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  have hp' := hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp'
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := hp'
  refine res2_stepG (R := posRead rd) σ x (gen ^ n) rest tail [fc, tc, lam] hp (fun l10 hb ↦ ?_) hA
  simp only [lrsBlk2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul,
    osLd, osAdd, osMul] at hb
  obtain ⟨hc, l12, l13, m14, a15, s15, l16, m17, s17⟩ := hb
  rw [stmtOk_call] at hc
  simp only [List.map_cons, List.map_nil] at hc
  have hw := hrq _ _ (by rw [← h4, ← h5]; exact hc)
  refine ⟨(σ (.n 12), σ (.n 13)), σ (.n 10), l10, l12, l13, ?_, ?_⟩
  · simp only [lrsStep, rqsW]; rw [← hw, ← m14, ← a15]; exact s15
  · simp only [lrsStep]; rw [← h6, ← loadHolds_unique l16 l13, ← m17]; exact s17

/-- The sum's partial values: `acc` after the first `j` queries. -/
def lrsAcc (n vo : ℕ) (pos cs : ℕ → E) (lam : E) (j : ℕ) : E :=
  lam ^ 2 * ∑ k ∈ Finset.range j, lam ^ k * ∏ t ∈ Finset.range n, rqsFac vo n cs (pos k) t

/-- **The sum's state** after the first `j` queries: `(lrsAcc j, λ^(2 + j))`. -/
theorem lrs_fold (n vo : ℕ) (pos cs : ℕ → E) (lam : E) :
    ∀ j, ((List.range j).map pos).foldl (lrsStep (rqsW n vo cs) lam) (0, lam * lam) =
      (lrsAcc n vo pos cs lam j, lam ^ 2 * lam ^ j)
  | 0 => by simp [lrsAcc, pow_two]
  | j + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, lrs_fold n vo pos cs lam j]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, lrsStep, rqsW, lrsAcc,
      Finset.sum_range_succ, Prod.mk.injEq]
    constructor <;> ring

/-- **`level_residual_sum`'s body returns `λ²·Σ_{k<Q} λ^k·w_k`** (`lrsAcc … Q`), at `g^(Q / resBatch)`,
`g^(Q % resBatch)`, `resBatch ≤ Q < ord g`, the positions it reads, its loops' bodies the templates and
`residual_query_slow` at `rq` returning the query weight. -/
theorem lsum_sound {name l1 l2 rq : FnId} {Q n vo : ℕ}
    (hf : FnIsP P name (osParams 6) (lsumBody l1 l2)) (hl1 : FnIsP P l1 (osParams 7) (lrsLoop1Body rq l1))
    (hl2 : FnIsP P l2 (osParams 7) (lrsLoop2Body rq l2)) (hQ8 : resBatch ≤ Q) (hQo : Q < ordG)
    {a rets : List E} (h : P.Rel rd name a rets) {pos cs : ℕ → E}
    (hrq : RqOk (P.Rel rd) rq n vo (a.getD 1 0) (a.getD 2 0) cs)
    (h4 : a.getD 4 0 = gen ^ (Q / resBatch)) (h5 : a.getD 5 0 = gen ^ (Q % resBatch))
    (hpos : ∀ k < Q, LoadHolds rd (a.getD 0 0) k (pos k)) :
    rets = [lrsAcc n vo pos cs (a.getD 3 0) Q] := by
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp h
  rw [hfind] at hf'
  cases hf'
  rw [hps] at hp
  have ha : ∀ i < 6, σ (.n i) = a.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  rw [hb, lsumBody, holdsList_flat_ret _ (resBodyA_flat 6 _ rfl l1 l2)] at hh
  obtain ⟨hok, hret⟩ := hh
  have h12 : σ (.n 12) = σ (.n 3) * σ (.n 3) := by
    have h := hok (osMul 12 3 3) (by simp [resBodyA])
    simp only [osMul, stmtOk_atom, holds_mul] at h
    exact h
  rw [← ha 1 (by native_decide), ← ha 2 (by native_decide)] at hrq
  have hra : resArgs σ 6 = [σ (.n 1), σ (.n 2), σ (.n 3)] := rfl
  obtain ⟨e6, -⟩ := resBodyG_sound (R := posRead rd) (np := 6) (F := lrsStep (rqsW n vo cs) (σ (.n 3)))
    (by native_decide) hQ8 hQo
    (show σ (.n 4) = _ by rw [ha 4 (by native_decide)]; exact h4) (show σ (.n 5) = _ by rw [ha 5 (by native_decide)]; exact h5)
    (fun i hi ↦ by rw [ha 0 (by native_decide)]; exact hpos i hi)
    (fun m hm0 hm hg ↦ lrsLoop1_sound hl1 hm0 hm _ _ _ _ _ hrq (by rwa [hra] at hg))
    (fun m _ _ hm0 hm hg ↦ lrsLoop2_sound hl2 hm0 hm _ _ _ _ _ hrq (by rwa [hra] at hg)) hok
  rw [← hret]
  simp only [List.map_cons, List.map_nil]
  rw [show resEnd 6 = 6 + 12 + osPowLen resBatch + 6 from rfl, e6, show 6 + 6 = 12 from rfl, h12, lrs_fold,
    ha 3 (by native_decide)]

/-- **`level_residual_slow`'s body returns `slowVal`**: at a zero flag the flag, else its sum's
value, `sum` returning `lrsAcc` at the query counts (`lsum_sound`). -/
theorem lrs_sound {C : CallRel} {Q n vo : ℕ} {sum : FnId} {fo : Fn} (hpar : fo.params = osParams 7)
    (hb : fo.body = lrsBody sum) {a rets : List E} (h : fo.Sem C rd a rets) {pos cs : ℕ → E}
    (hsum : ∀ r, C sum [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0, a.getD 5 0, a.getD 6 0] [r] →
      r = lrsAcc n vo pos cs (a.getD 3 0) Q) :
    rets = [slowVal Q n vo pos cs (a.getD 3 0) (a.getD 4 0)] := by
  obtain ⟨σ, hp, hh⟩ := h
  rw [hpar] at hp
  subst hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ] at hsum ⊢
  rw [hb] at hh
  simp only [lrsBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hh
  obtain ⟨-, hz, hnz⟩ := hh
  by_cases h4 : σ (.n 4) = 0
  · obtain ⟨c7, c8, hr⟩ := hz h4
    rw [← hr, c8, c7, h4, slowVal, ite_eq_left rfl]
  · obtain ⟨hs, c8, hr⟩ := hnz h4
    rw [← hr, c8, hsum _ hs, slowVal, ite_eq_right h4, lrsAcc]
    rfl

end
end LeanVM.Guest.B1.Whir
