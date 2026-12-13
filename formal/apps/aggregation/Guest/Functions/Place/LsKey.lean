/-
  Guest.Functions.Place.LsKey

  `level_residual_slow` placed at every entry of `lrsTable`, its sum's buffer honest.
-/

module

public import Guest.Functions.Place.LrProof
import Guest.StmtsAppend
import Guest.Functions.Whir.SlowSound
import Guest.Functions.Whir.SlowComplete
public import Guest.Functions.Place.LrLoops
import Guest.Functions.Common.Vc
public import Guest.Functions.Whir.SlowLevel
import Guest.Memory.GuestWf
import Guest.Functions.Whir.HelperAll
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `level_residual_slow`, placed

`level_residual_slow` at `fp` allocates nothing: at a zero flag it returns it (`lrs_relAtIn0`), else it calls its sum
at `fp + fs name` (`lrs_relAtIn1`). The sum is `level_residual`'s body (`resBody true`, `res_key`): one buffer of
states `(acc, pw)` from `(0, λ²)` (`resW`), its loops placed after it (`lrsLoop1_complete`, `lrsLoop2_complete`).

* `lsKey`: at a flag `z ∈ {0, 1}`, the helper by its frame, its sum's frame and buffer (`lsLb`) and the loops'
  trees, on every memory holding the buffer and the caller's words.
-/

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

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol.Verifier LeanVM.Guest.Memory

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

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

/-! ## The helper, placed -/

/-- `level_residual_slow`'s body before its `ret`. -/
theorem lrsBody_split (sum : FnId) :
    lrsBody sum = [.ite (.n 4) [.atom (.copy (.n 7) (.n 4))]
      [.call sum [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6] [.n 7]], .atom (.copy (.n 8) (.n 7))] ⧺ [.ret [.n 8]] := rfl

/-- **`level_residual_slow` at a zero flag, placed** at `fp`: its frame alone. -/
theorem lrs_relAtIn0 {name sum : FnId} (hl : FnIs name (osParams 7) (lrsBody sum))
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {R : ℕ → Prop} {fp : ℕ} {P F T lam gb gr : E} :
    RelAtIn coreProgram fs cert rd R (fun _ ↦ False) fp (fs name) name [P, F, T, lam, 0, gb, gr] [0] := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  set σ := lrVal [P, F, T, lam, 0, gb, gr, 0, 0] with hσ
  have h4 : σ (.n 4) = 0 := rfl
  set es : List Ev := [.inK (.n 4), .atom (.copy (.n 7) (.n 4)), .atom (.copy (.n 8) (.n 7))] with hes
  have hw : walk σ fn.body = .ret es [.n 8] := by
    rw [hb]
    simp [lrsBody, walk, walk1, Out.seq, Out.pre, h4, hes]
  have hal : allocs σ es = [] := rfl
  have h := relAtIn_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    coreProgram_wf (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := 0)
    (args := [P, F, T, lam, 0, gb, gr]) (rets := [0])
    hf (Or.inl (lr_notLoop hf (by simp) (hb.trans (lrsBody_split sum)))) (by rw [hps]; rfl) hw rfl
    (fun e he ↦ ?_) (by rw [hal]; rfl) (fun q hq ↦ by simp [hes, addrs, Ev.addr?] at hq)
    (by rw [show calls es = [] from rfl]; exact lr_kidsFromIn_nil)
    (fun A hA ↦ by simp [hes, loadAddrs, Ev.loadAddr?] at hA) (fun _ h ↦ h.elim)
  · rwa [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h
  · simp only [hes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show IsInK (σ (.n 4)); rw [h4, ← ofK_zero]; exact ofK_isInK 0
    · rfl
    · rfl

/-- **`level_residual_slow` at the flag `1`, placed** at `fp`: its frame, then its sum's tree of `m`
words at `fp + fs name`. -/
theorem lrs_relAtIn1 {name sum : FnId} (hl : FnIs name (osParams 7) (lrsBody sum))
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {R Rk : ℕ → Prop} {fp m : ℕ}
    {P F T lam gb gr r : E}
    (hS : RelAtIn coreProgram fs cert rd Rk (fun _ ↦ False) (fp + fs name) m sum [P, F, T, lam, gb, gr] [r])
    (hRk : ∀ i, Rk i → R i) :
    RelAtIn coreProgram fs cert rd R (fun _ ↦ False) fp (fs name + m) name [P, F, T, lam, 1, gb, gr] [r] := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  set σ := lrVal [P, F, T, lam, 1, gb, gr, r, r] with hσ
  have h4 : σ (.n 4) = 1 := rfl
  set es : List Ev := [.inK (.n 4), .call sum [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6] [.n 7],
    .atom (.copy (.n 8) (.n 7))] with hes
  have hw : walk σ fn.body = .ret es [.n 8] := by
    rw [hb]
    simp [lrsBody, walk, walk1, Out.seq, Out.pre, h4, hes]
  have hal : allocs σ es = [] := rfl
  have h := relAtIn_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    coreProgram_wf (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := m + 0)
    (args := [P, F, T, lam, 1, gb, gr]) (rets := [r])
    hf (Or.inl (lr_notLoop hf (by simp) (hb.trans (lrsBody_split sum)))) (by rw [hps]; rfl) hw rfl
    (fun e he ↦ ?_) (by rw [hal]; rfl) (fun q hq ↦ by simp [hes, addrs, Ev.addr?] at hq) ?_
    (fun A hA ↦ by simp [hes, loadAddrs, Ev.loadAddr?] at hA) (fun _ h ↦ h.elim)
  · rwa [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h
  · simp only [hes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show IsInK (σ (.n 4)); rw [h4, ← pow_zero gen]; exact gen_pow_isInK 0
    · trivial
    · rfl
  · rw [show calls es = [⟨sum, [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6], [.n 7], true⟩] from rfl, hal]
    refine ⟨m, 0, Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (Or.inl (hRk i hi)), ?_, ?_⟩
    · simp only [↓reduceIte, List.sum_nil, Nat.add_zero]
      exact hS
    · exact lr_kidsFromIn_nil

/-! ## The key -/

/-- The sum's buffer at the flag `z`: none at `0`, else its states (`resW`) after the helper's and the sum's
frames. -/
def lsLb (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E) (Q : ℕ) (z : E)
    (fp : ℕ) : Layout :=
  if z = 0 then [] else resLb fs sum F (0, lam * lam) p Q (fp + fs name)

/-- The words of `level_residual_slow`'s tree beyond the loops': its frame, and at a nonzero flag its sum's frame
and buffer. -/
def lsN (fs : FnId → ℕ) (name sum : FnId) (Q : ℕ) (z : E) : ℕ :=
  if z = 0 then fs name else fs name + (fs sum + (resSizes Q).sum)

theorem lsLb_within (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E)
    (Q : ℕ) (z : E) (fp : ℕ) : Within (lsLb fs name sum F lam p Q z fp) fp (lsN fs name sum Q z) := by
  unfold lsLb lsN
  split
  · intro q hq; simp at hq
  · intro e he
    simp only [resLb, List.mem_singleton] at he
    subst he
    simp only [resW_length, resSizes, List.sum_cons, List.sum_nil]
    omega

theorem lsLb_disj (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E)
    (Q : ℕ) (z : E) (fp : ℕ) : DisjL (lsLb fs name sum F lam p Q z fp) := by
  unfold lsLb
  split
  · exact .nil
  · simp [resLb, DisjL]

/-- Every entry of `lrsTable` reads few challenges, by the kernel. -/
theorem lrsTable_small : ∀ e ∈ lrsTable, e.2.1 + e.2.2.1 ≤ 2 ^ 20 := by decide +kernel

/-- **`level_residual_slow` at `fp`, its sum's buffer honest**: by its frame, its sum's frame and buffer and its
loops' trees of `m` words, on every memory holding the buffer and the caller's words. -/
theorem lsKey {e : FnId × ℕ × ℕ × ℕ × FnId × FnId × FnId × FnId} (he : e ∈ lrsTable)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {Q : ℕ} (hQ8 : resBatch ≤ Q) (hQo : Q < ordG)
    {Lin : Layout} {P F T lam z : E} {p cs : ℕ → E} (hz : z = 0 ∨ z = 1)
    (hreg : RegPtrs [(0, Q), (1, e.2.1), (2, e.2.2.1)]
      [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)] (RegionL Lin))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd P k (p k)) ∧ (∀ t < e.2.1, LoadHolds rd F t (cs t)) ∧
        ∀ j < e.2.2.1, LoadHolds rd T j (cs (e.2.1 + j))) (fp : ℕ) :
    ∃ m, ∀ rd, LowDef κ rd →
      MemL rd (lsLb fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (e.2.1 + e.2.2.1) e.2.2.2.1 cs) lam) lam p Q z fp ++ Lin) →
      RelAtIn coreProgram fs cert rd (RegionL Lin) (fun _ ↦ False) fp
        (lsN fs e.1 e.2.2.2.2.1 Q z + m) e.1 [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
        [slowVal Q (e.2.1 + e.2.2.1) e.2.2.2.1 p cs lam z] := by
  obtain ⟨⟨fo, hfo, hpo, hbo⟩, hsum, hl1, hl2⟩ := lrsTable_ok e he
  have hrqT := lrsTable_shapes e he
  obtain ⟨name, pre, yr, vo, sum, loop1, loop2, rq⟩ := e
  simp only at hfo hpo hbo hsum hl1 hl2 hrqT hreg hmem ⊢
  have hlrs : FnIs name (osParams 7) (lrsBody sum) := ⟨fo, hfo, hpo, hbo⟩
  rcases hz with rfl | rfl
  · refine ⟨0, fun rd _ _ ↦ ?_⟩
    simp only [lsN, slowVal, ↓reduceIte, Nat.add_zero]
    exact lrs_relAtIn0 hlrs fs cert
  have h10 : (1 : E) ≠ 0 := one_ne_zero
  obtain ⟨fr, hfr, hpr, hbr⟩ := rqsTable_ok _ hrqT
  obtain ⟨hpre, hinv⟩ := rqsTable_shapes _ hrqT
  have hrqF : FnIs rq (osParams 3) (rqsBody pre yr vo) := ⟨fr, hfr, hpr, hbr⟩
  have hrq : ∀ rd : Reader, (∀ t < pre, LoadHolds rd F t (cs t)) → (∀ j < yr, LoadHolds rd T j (cs (pre + j))) →
      ∀ x, coreProgram.Rel rd rq [x, F, T] [rqsW (pre + yr) vo cs x] := fun rd hf hy x ↦
    ⟨1, (Functions.relN_succ_iff_fnSem hfr 0 _ _).mpr (rqs_complete hpre hinv (hpr.trans osParams_three) hbr hf hy)⟩
  obtain ⟨m, hm⟩ := res_key (sm := true) (lsumBody_res loop1 loop2 ▸ hsum)
    (ls_pureIn hl1 (lrsLoop1_pure rq loop1) hrqF) List.mem_cons_self
    (ls_pureIn hl2 (lrsLoop2_pure rq loop2) hrqF) List.mem_cons_self
    (F := lrsStep (rqsW (pre + yr) vo cs) lam) (f1 := cs) (f2 := fun j ↦ cs (pre + j)) hQo fs cert κ
    (Lin := Lin) (P := P) (X1 := F) (X2 := T) (X3 := lam) (n1 := pre) (n2 := yr) (fun q hq t ht ↦ by
      obtain ⟨i, h1, h2⟩ := hreg q hq t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨i, h1, h2⟩) hmem
    (fun rd _ hP hF hT hrc hg ↦ lrsLoop1_complete hl1 (Nat.div_pos hQ8 (by norm_num [resBatch]))
      (hrq rd hF hT) hP hrc hg)
    (fun rd _ hP hF hT hrs hg ↦ lrsLoop2_complete hl2 (pos_of_guard hg) (hrq rd hF hT)
      (fun k hk ↦ by
        have := Nat.div_add_mod Q resBatch
        rw [loadHolds_mul_gen_pow]; exact hP _ (by omega)) hrs hg) (fp + fs name)
  refine ⟨m, fun rd hl hL ↦ ?_⟩
  have hS := hm rd hl (by rwa [lsLb, ite_eq_right h10] at hL)
  have hret : resOut true (resAt (lrsStep (rqsW (pre + yr) vo cs) lam) (0, resZ true lam) p Q) =
      [slowVal Q (pre + yr) vo p cs lam 1] := by
    simp only [resOut, resZ, resAt, lrs_fold, slowVal, ite_eq_right h10, lrsAcc]
    rfl
  rw [hret] at hS
  have h := lrs_relAtIn1 hlrs fs cert hS (fun i hi ↦ hi)
  rw [lsN, ite_eq_right h10, show fs name + (fs sum + (resSizes Q).sum) + m =
    fs name + (fs sum + (resSizes Q).sum + m) by omega]
  exact h

end
end LeanVM.Guest.Functions
