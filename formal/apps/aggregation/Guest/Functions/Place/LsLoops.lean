/-
  Guest.Functions.Place.LsLoops

  `level_residual_sum`'s loops hold at their honest arguments and, with its `residual_query_slow`,
  place nothing.
-/

module

public import Guest.Functions.Whir.SlowSound
public import Guest.Functions.Whir.SlowComplete
public import Guest.Functions.Place.LrPure
public import Guest.Functions.Place.LrLoops
import Guest.Functions.Common.Vc
import Guest.StmtsAppend

/-!
# The slow sum's loops

The loops are `level_residual`'s frames (`res1_complete`, `res2_complete`, `Place/LrLoops.lean`) around the slow
steps `acc ← acc + pw·w`, `pw ← pw·λ` (`lrsStep`), `w` the query weight `residual_query_slow` returns:

* `lrsSteps_complete`: the batches' steps hold at their values `lrsVals`;
* `lrsLoop1_complete`, `lrsLoop2_complete`: the loops, entered at `1`, their `residual_query_slow` returning the
  weight at every position;
* `rqs_pure`, `lrsLoop1_pure`, `lrsLoop2_pure`, `ls_pureIn`: the loops place nothing and call only themselves and
  their `residual_query_slow`, which places nothing and calls nothing.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol.Verifier LeanVM.Guest.Memory Common.Parameters

@[expose] public section

/-! ## Purity -/

theorem rqsSteps_pure (S : List FnId) (pre vo : ℕ) :
    ∀ f t, (rqsSteps pre vo t f).all (Stmt.pure S) = true
  | 0, _ => rfl
  | f + 1, t => by
    rw [rqsSteps, List.all_append, rqsSteps_pure S pre vo f (t + 1), Bool.and_true]
    simp [rqsStep, Stmt.pure, atomUnplaced]

/-- **`residual_query_slow` places nothing and calls nothing.** -/
theorem rqs_pure (S : List FnId) (pre yr vo : ℕ) : Stmt.pureList S (rqsBody pre yr vo) = true := by
  rw [pureList_eq_all, rqsBody, rqsPre, List.all_append, List.all_append, List.all_append,
    rqsSteps_pure]
  simp [rqsHead, Stmt.pure, atomUnplaced]

theorem lrsSteps_pure (S : List FnId) (rq : FnId) (hrq : rq ∈ S) (y : ℕ) :
    ∀ (js : List ℕ) (a p k : ℕ), (lrsSteps rq y js a p k).1.all (Stmt.pure S) = true
  | [], _, _, _ => rfl
  | j :: js, a, p, k => by
    simp [lrsSteps, Stmt.pure, atomUnplaced, osLd, osMul, osAdd, hrq, lrsSteps_pure S rq hrq y js]

/-- **The batches' loop places nothing and calls only itself and its `residual_query_slow`.** -/
theorem lrsLoop1_pure (rq name : FnId) : Stmt.pureList [name, rq] (lrsLoop1Body rq name) = true := by
  rw [pureList_eq_all]
  simp only [lrsLoop1Body, resLoop1Body, osBatchPow, List.all_append, osPowSteps_pure,
    lrsSteps_pure [name, rq] rq (by simp), Bool.true_and]
  simp [Stmt.pure, atomUnplaced, osLoopTail]

/-- **The rest's loop places nothing and calls only itself and its `residual_query_slow`.** -/
theorem lrsLoop2_pure (rq name : FnId) : Stmt.pureList [name, rq] (lrsLoop2Body rq name) = true := by
  rw [pureList_eq_all]
  simp [lrsLoop2Body, resLoop2Body, lrsBlk2, Stmt.pure, atomUnplaced, osLoopTail]

theorem ls_pureIn {loop rq : FnId} {body : List Stmt} {pre yr vo : ℕ}
    (hl : FnIs loop (osParams 7) body) (hp : Stmt.pureList [loop, rq] body = true)
    (hr : FnIs rq (osParams 3) (rqsBody pre yr vo)) : coreProgram.PureIn [loop, rq] := by
  intro g hg fn hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · obtain ⟨fl, hfl, -, hbl⟩ := hl
    rw [hfl] at hf; cases hf; rw [hbl]; exact hp
  · obtain ⟨fr, hfr, -, hbr⟩ := hr
    rw [hfr] at hf; cases hf; rw [hbr]; exact rqs_pure _ pre yr vo

/-! ## The batches' loop -/

/-- The slow steps' values from the state `s` over the positions `ps`: each position, its weight `w`, `pw·w`, the
next state. -/
def lrsVals (w : E → E) (lam : E) : List E → E × E → List E
  | [], _ => []
  | x :: xs, s => [x, w x, s.2 * w x, s.1 + s.2 * w x, s.2 * lam] ++ lrsVals w lam xs (lrsStep w lam s x)

theorem lrsSteps_end (rq : FnId) (y : ℕ) : ∀ (js : List ℕ) (a p k : ℕ),
    (lrsSteps rq y js a p k).2.2.2 = k + 5 * js.length
  | [], _, _, _ => by simp [lrsSteps]
  | j :: js, a, p, k => by
    rw [show (lrsSteps rq y (j :: js) a p k).2.2.2 = (lrsSteps rq y js (k + 3) (k + 4) (k + 5)).2.2.2 from rfl,
      lrsSteps_end rq y js, List.length_cons]
    ring

/-- **The slow steps hold at their values**: the positions read at `y`, the weights returned by `rq`, the state from
`s` at `a`, `p` advanced by `lrsStep`, `λ` at `6`. -/
theorem lrsSteps_complete {C : CallRel} {rd : Reader} {σ : Val} {rq : FnId} {y : ℕ} {w : E → E}
    (hrq : ∀ x, C rq [x, σ (.n 4), σ (.n 5)] [w x]) :
    ∀ (js : List ℕ) (ps : List E) (a p k : ℕ) (s : E × E),
      List.Forall₂ (fun j x ↦ LoadHolds rd (σ (.n y)) j x) js ps → (σ (.n a), σ (.n p)) = s →
      (∀ i < 5 * js.length, σ (.n (k + i)) = (lrsVals w (σ (.n 6)) ps s).getD i 0) →
      AllOk C rd σ (lrsSteps rq y js a p k).1 ∧
        (σ (.n (lrsSteps rq y js a p k).2.1), σ (.n (lrsSteps rq y js a p k).2.2.1)) =
          ps.foldl (lrsStep w (σ (.n 6))) s
  | [], _, _, _, _, _, .nil, hs, _ => ⟨allOk_nil, hs⟩
  | j :: js, x :: xs, a, p, k, s, .cons hx hF, hs, hv => by
    have v : ∀ i < 5, σ (.n (k + i)) = [x, w x, s.2 * w x, s.1 + s.2 * w x, s.2 * σ (.n 6)].getD i 0 :=
      fun i hi ↦ by
        rw [hv i (by simp; omega), lrsVals, List.getD_append _ _ _ _ (by simp; omega)]
    have v0 : σ (.n k) = x := v 0 (by omega)
    have v1 : σ (.n (k + 1)) = w x := v 1 (by omega)
    have v2 : σ (.n (k + 2)) = s.2 * w x := v 2 (by omega)
    have v3 : σ (.n (k + 3)) = s.1 + s.2 * w x := v 3 (by omega)
    have v4 : σ (.n (k + 4)) = s.2 * σ (.n 6) := v 4 (by omega)
    obtain ⟨ih1, ih2⟩ := lrsSteps_complete hrq js xs (k + 3) (k + 4) (k + 5) (lrsStep w (σ (.n 6)) s x) hF
      (by rw [v3, v4]; rfl) fun i hi ↦ by
        rw [show k + 5 + i = k + (5 + i) by ring, hv (5 + i) (by simp; omega), lrsVals,
          List.getD_append_right _ _ _ _ (by simp)]
        simp
    refine ⟨?_, ih2⟩
    simp only [lrsSteps]
    rw [allOk_append]
    refine ⟨?_, ih1⟩
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_load, holds_add, holds_mul,
      osLd, osAdd, osMul, List.map_cons, List.map_nil]
    rw [v0, v1, v2, v3, v4, show σ (.n a) = s.1 from congrArg Prod.fst hs,
      show σ (.n p) = s.2 from congrArg Prod.snd hs]
    exact ⟨hx, hrq x, rfl, rfl, rfl⟩

/-- **The batches' loop holds at its honest arguments**: entered at `1` with the bound `g^(q/resBatch)`, its
`residual_query_slow` returning the weight at every position. -/
theorem lrsLoop1_complete {name rq : FnId} (hfn : FnIs name (osParams 7) (lrsLoop1Body rq name))
    {rd : Reader} {n vo q : ℕ} {cs Pos : ℕ → E} {P CH Fp Tp lam : E} (hn0 : 0 < q / resBatch)
    (hrq : ∀ x, coreProgram.Rel rd rq [x, Fp, Tp] [rqsW n vo cs x])
    (hpos : ∀ k < q, LoadHolds rd P k (Pos k))
    (hrc : ∀ i ≤ q / resBatch,
      ResPair rd CH i (resAt (lrsStep (rqsW n vo cs) lam) (0, lam * lam) Pos (resBatch * i))) :
    1 + gen ^ (q / resBatch) ≠ 0 → coreProgram.Rel rd name [1, gen ^ (q / resBatch), P, CH, Fp, Tp, lam] [] := by
  have hend := lrsSteps_end rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3) (7 + batchLen + 4)
    (7 + batchLen + 5)
  refine res1_complete (st := lrsSteps rq (7 + batchLen) (List.range resBatch) (7 + batchLen + 3)
    (7 + batchLen + 4) (7 + batchLen + 5)) hfn
    (by simp [res1A, osBatchPow, osPowSteps_flat, Stmt.flat, osLoopTailA, lrsSteps_flat])
    (by rw [hend]; omega) hn0 hpos hrc fun j _ σ0 h0 hp hs ↦ ?_
  set ps := (List.range resBatch).map fun i ↦ Pos (resBatch * j + i)
  refine ⟨fun i ↦ (lrsVals (rqsW n vo cs) lam ps (σ0 (7 + batchLen + 3), σ0 (7 + batchLen + 4))).getD
    (i - (7 + batchLen + 5)) 0, fun σ hb ha ↦ ?_⟩
  have e6 : σ (.n 6) = lam := (hb 6 (by omega)).trans (h0 6 (by omega))
  obtain ⟨hok, hst⟩ := lrsSteps_complete (C := coreProgram.Rel rd) (σ := σ) (w := rqsW n vo cs)
    (fun x ↦ by rw [hb 4 (by omega), hb 5 (by omega), h0 4 (by omega), h0 5 (by omega)]; exact hrq x)
    (List.range resBatch) ps (7 + batchLen + 3) (7 + batchLen + 4) (7 + batchLen + 5)
    (σ0 (7 + batchLen + 3), σ0 (7 + batchLen + 4))
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun i hi ↦ by
      rw [hb (7 + batchLen) (by omega)]; exact hp i (List.mem_range.mp hi)))
    (by rw [hb (7 + batchLen + 3) (by omega), hb (7 + batchLen + 4) (by omega)]) fun i hi ↦ by
      rw [ha (7 + batchLen + 5 + i) (by omega) (by rw [hend]; omega)]
      simp only [e6, Nat.add_sub_cancel_left]
  refine ⟨hok, ?_⟩
  rw [hst, e6, show resBatch * (j + 1) = resBatch * j + resBatch by ring, resAt_add, ← hs]

/-- **The rest's loop holds at its honest arguments**: entered at `1` with the bound `g^r`. -/
theorem lrsLoop2_complete {name rq : FnId} (hfn : FnIs name (osParams 7) (lrsLoop2Body rq name))
    {rd : Reader} {n vo nb r : ℕ} {cs Pos : ℕ → E} {RS T Fp Tp lam : E} (hr0 : 0 < r)
    (hrq : ∀ x, coreProgram.Rel rd rq [x, Fp, Tp] [rqsW n vo cs x])
    (hpos : ∀ k < r, LoadHolds rd T k (Pos (resBatch * nb + k)))
    (hrs : ∀ t ≤ r,
      ResPair rd RS t (resAt (lrsStep (rqsW n vo cs) lam) (0, lam * lam) Pos (resBatch * nb + t))) :
    1 + gen ^ r ≠ 0 → coreProgram.Rel rd name [1, gen ^ r, RS, T, Fp, Tp, lam] [] := by
  refine res2_complete hfn (by simp [res2A, lrsBlk2, osLoopTailA, Stmt.flat]) (by omega) hr0 hpos hrs
    fun j _ σ0 h0 h10 hp0 hp1 ↦ ?_
  set w := rqsW n vo cs
  set s := resAt (lrsStep w lam) (0, lam * lam) Pos (resBatch * nb + j)
  set x := Pos (resBatch * nb + j)
  refine ⟨fun i ↦ [w x, s.1, s.2, s.2 * w x, s.1 + s.2 * w x, s.2, s.2 * lam].getD (i - 11) 0,
    fun σ hb ha ↦ ?_⟩
  have v11 : σ (.n 11) = w x := ha 11 (by omega) (by omega)
  have v12 : σ (.n 12) = s.1 := ha 12 (by omega) (by omega)
  have v13 : σ (.n 13) = s.2 := ha 13 (by omega) (by omega)
  have v14 : σ (.n 14) = s.2 * w x := ha 14 (by omega) (by omega)
  have v15 : σ (.n 15) = s.1 + s.2 * w x := ha 15 (by omega) (by omega)
  have v16 : σ (.n 16) = s.2 := ha 16 (by omega) (by omega)
  have v17 : σ (.n 17) = s.2 * lam := ha 17 (by omega) (by omega)
  have e4 : σ (.n 4) = Fp := (hb 4 (by omega)).trans (h0 4 (by omega))
  have e5 : σ (.n 5) = Tp := (hb 5 (by omega)).trans (h0 5 (by omega))
  have e6 : σ (.n 6) = lam := (hb 6 (by omega)).trans (h0 6 (by omega))
  have e8 : σ (.n 8) = σ0 8 := hb 8 (by omega)
  have e10 : σ (.n 10) = x := (hb 10 (by omega)).trans h10
  have h1 : (resAt (lrsStep w lam) (0, lam * lam) Pos (resBatch * nb + j + 1)) = (s.1 + s.2 * w x, s.2 * lam) :=
    resAt_succ _ _ _ _
  rw [h1] at hp1
  simp only [lrsBlk2, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call, holds_load, holds_add,
    holds_mul, osLd, osAdd, osMul, List.map_cons, List.map_nil]
  rw [e4, e5, e6, e8, e10, v11, v12, v13, v14, v15, v16, v17]
  exact ⟨hrq x, hp0.1, hp0.2, rfl, rfl, hp1.1, hp0.2, rfl, hp1.2⟩

end
end LeanVM.Guest.Functions.Whir
