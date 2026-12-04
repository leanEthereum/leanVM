/-
  Guest.Functions.Whir.SlowLevel

  The function level for `level_residual_slow`, `level_residual_sum` and its loops: a level's unfactored residual sum,
  `0` at a zero flag.
-/

module

public import Guest.Functions.Whir.SlowQuery
public import Guest.Functions.Whir.SlowSpec
public import Guest.Functions.Whir.SlowT
public import Guest.Functions.Whir.LrSound
import Guest.Functions.Common.Vc

/-!
# `level_residual_slow`

`level_residual_slow__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, z, g^b, g^r)` returns `z` at `z = 0`, else
`level_residual_sum__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, g^b, g^r)`, which walks the `Q = resBatch·b + r`
queries as `level_residual` does (`resBodyA`, `LrSound.lean`), its two-cell state `(acc, pw)` from `(0, λ²)` advanced
by `acc ← acc + pw·w_k`, `pw ← pw·λ` (`lrsStep`), `w_k` the query weight `residual_query_slow` returns at
`positions[k]`, and returns the sum. Their bodies are `lrsBody sum`, `lsumBody l1 l2`, `lrsLoop1Body rq l1` and
`lrsLoop2Body rq l2` (`Whir/SlowT.lean`).

* `lrsSteps_val`: the batches' loop's steps advance the state by `lrsStep`;
* `lrsLoop1_sound`, `lrsLoop2_sound`: the loops' iterations (`ResIterF`, `RestIterF`, `LrSound.lean`);
* `lsum_sound`: the sum returns `λ²·Σ_{k<Q} λ^k·w_k` (`lrsAcc`), by `resBody_sound`;
* `lrs_sound`: `level_residual_slow` returns `slowVal`: `0` at `z = 0`, else the sum.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier Common.Parameters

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
  have hflat : (res1A (lrsSteps rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3) (7 + batchLen + 4)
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
  refine res1_step σ x (gen ^ n) pos st fc tc lam hp (fun hst ↦ ?_) hA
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
  have hflat : (res2A (lrsBlk2 rq) ++ osLoopTailA 18).all Stmt.flat = true := by
    simp [res2A, lrsBlk2, osLoopTailA, Stmt.flat]
  refine loop_guarded (rest := [rest, tail, fc, tc, lam]) hn0 hn rfl (loop_sound_flat hf hflat hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  have hp' := hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp'
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := hp'
  refine res2_step σ x (gen ^ n) rest tail fc tc lam hp (fun hb ↦ ?_) hA
  simp only [lrsBlk2, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add, holds_mul,
    osLd, osAdd, osMul] at hb
  obtain ⟨hc, l12, l13, m14, a15, s15, l16, m17, s17⟩ := hb
  rw [stmtOk_call] at hc
  simp only [List.map_cons, List.map_nil] at hc
  have hw := hrq _ _ (by rw [← h4, ← h5]; exact hc)
  refine ⟨(σ (.n 12), σ (.n 13)), l12, l13, ?_, ?_⟩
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
  rw [hb, lsumBody, holdsList_flat_ret _ (resBodyA_flat _ rfl l1 l2)] at hh
  obtain ⟨hok, hret⟩ := hh
  have h12 : σ (.n 12) = σ (.n 3) * σ (.n 3) := by
    have h := hok (osMul 12 3 3) (by simp [resBodyA])
    simp only [osMul, stmtOk_atom, holds_mul] at h
    exact h
  rw [← ha 1 (by decide), ← ha 2 (by decide)] at hrq
  obtain ⟨e6, -⟩ := resBody_sound (F := lrsStep (rqsW n vo cs) (σ (.n 3))) hQ8 hQo
    (by rw [ha 4 (by decide)]; exact h4) (by rw [ha 5 (by decide)]; exact h5)
    (fun i hi ↦ by rw [ha 0 (by decide)]; exact hpos i hi)
    (fun m hm0 hm hg ↦ lrsLoop1_sound hl1 hm0 hm _ _ _ _ _ hrq hg)
    (fun m _ _ hm0 hm hg ↦ lrsLoop2_sound hl2 hm0 hm _ _ _ _ _ hrq hg) hok
  rw [← hret]
  simp only [List.map_cons, List.map_nil]
  rw [e6, h12, lrs_fold, ha 3 (by decide)]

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
end LeanVM.Guest.Functions.Whir
