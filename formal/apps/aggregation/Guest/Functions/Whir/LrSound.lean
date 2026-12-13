/-
  Guest.Functions.Whir.LrSound

  `level_residual` (a level's residual chains at the terminal point: the batches' loop, then the
  rest's), soundly.
-/

module

public import Guest.Functions.Whir.ResLoop
public import Guest.Functions.Whir.HelperT
import Guest.StmtsAppend
public import Guest.Functions.Whir.DataSpecP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `level_residual`, soundly

`MeaningLevelResidual q cols nhs hbits`: on `[queries, row_d, hs, mu, ..]`, for the basis row `D` at
`row_d`, the high part `hsv` at `hs`, and the queries' positions `Pos` and rows' folds `Fold` at
`queries`, the returns are the two chains `h ← (h + P(p))·μ`, `hh ← (hh + H(p) + f)·μ` over the
`q` queries from `0, 0` (`resFold`, `lrP`, `lrH`). `lr_sound`: a call of a specialization whose body and loops are the
templates, at `g^(q / resBatch)`, `g^(q % resBatch)` its last arguments, establishes it.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

variable {P : Program} {rd : Reader}

/-- The vanishing tables' offset of `cols` message columns. -/
abbrev lrVo (cols : ℕ) : ℕ := cols * (cols + 1) / 2

/-- A query's residual product over `cols` columns, the basis row `D`. -/
def lrP (cols : ℕ) (D : ℕ → E) (x : E) : E := residualProd (osVals (lrVo cols) cols) x D cols

/-- A query's high share over `cols` columns, the high part `hsv` of `nhs` coefficients and
`hbits` index bits. -/
def lrH (cols nhs hbits : ℕ) (hsv : List E) (x : E) : E :=
  residualChain (osVals (lrVo cols) cols) x cols *
    novelSum hsv (residualChain (osVals (lrVo cols) cols) x) nhs hbits

/-- **What `level_residual__L{cols}_L{nhs}_L{hbits}` establishes** at `q` queries on
`[queries, row_d, hs, mu, g^(q / resBatch), g^(q % resBatch)]`. -/
def MeaningLevelResidual (q cols nhs hbits : ℕ) (rd : Reader) (args rets : List E) : Prop :=
  ∀ (D : ℕ → E) (hsv : List E) (Pos Fold : ℕ → E),
    (∀ s < cols, LoadHolds rd (args.getD 1 0) s (D s)) →
    hsv.length = nhs → (∀ c < nhs, LoadHolds rd (args.getD 2 0) c (hsv.getD c 0)) →
    (∀ i < q, LoadHolds rd (args.getD 0 0) i (Pos i)) →
    (∀ i < q, LoadHolds rd (args.getD 0 0) (qFold + i) (Fold i)) →
    rets = [(resFold (lrP cols D) (lrH cols nhs hbits hsv) (args.getD 3 0) (0, 0)
        ((List.range q).map fun i ↦ (Pos i, Fold i))).1,
      (resFold (lrP cols D) (lrH cols nhs hbits hsv) (args.getD 3 0) (0, 0)
        ((List.range q).map fun i ↦ (Pos i, Fold i))).2]

/-! ## The batches' loop -/

/-- The batches' loop's steps. -/
def lr1St (cols nhs hbits : ℕ) : List Stmt × ℕ × ℕ × ℕ :=
  osResSteps (7 + batchLen) 4 0 5 0 (lrVo cols) cols nhs hbits 6 (List.range resBatch)
    (7 + batchLen + 3) (7 + batchLen + 4) (7 + batchLen + 5)

/-- The batches' loop's body before its tail. -/
def lr1A (cols nhs hbits : ℕ) : List Stmt :=
  (osBatchPow 7).1 ⧺ [osMul (7 + batchLen) 2 (osBatchPow 7).2, osMul (7 + batchLen + 1) 3 0,
    osMul (7 + batchLen + 2) (7 + batchLen + 1) 0, osLd (7 + batchLen + 3) (7 + batchLen + 2) 0,
    osLd (7 + batchLen + 4) (7 + batchLen + 2) 1] ⧺ (lr1St cols nhs hbits).1 ⧺
    [osLd (lr1St cols nhs hbits).2.1 (7 + batchLen + 2) 2,
      osLd (lr1St cols nhs hbits).2.2.1 (7 + batchLen + 2) 3]

/-- A batches' loop's body before its tail, its steps `st` (`resLoop1Body`). -/
def res1A (st : List Stmt × ℕ × ℕ × ℕ) : List Stmt :=
  (osBatchPow 7).1 ⧺ [osMul (7 + batchLen) 2 (osBatchPow 7).2, osMul (7 + batchLen + 1) 3 0,
    osMul (7 + batchLen + 2) (7 + batchLen + 1) 0, osLd (7 + batchLen + 3) (7 + batchLen + 2) 0,
    osLd (7 + batchLen + 4) (7 + batchLen + 2) 1] ⧺ st.1 ⧺
    [osLd st.2.1 (7 + batchLen + 2) 2, osLd st.2.2.1 (7 + batchLen + 2) 3]

theorem resLoop1Body_split (st : List Stmt × ℕ × ℕ × ℕ) (name : FnId) :
    resLoop1Body st name =
      (res1A st ++ osLoopTailA st.2.2.2) ⧺
        [.callIf (.n (st.2.2.2 + 2)) name (.n (st.2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ .n (i + 1)),
          .ret []] := by
  simp only [resLoop1Body, res1A, osLoopTail_split, List.append_assoc]

theorem lrLoop1Body_split (cols nhs hbits : ℕ) (name : FnId) :
    lrLoop1Body cols nhs hbits name =
      (lr1A cols nhs hbits ++ osLoopTailA (lr1St cols nhs hbits).2.2.2) ⧺
        [.callIf (.n ((lr1St cols nhs hbits).2.2.2 + 2)) name
          (.n ((lr1St cols nhs hbits).2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ .n (i + 1)),
          .ret []] := by
  simp only [lrLoop1Body, resLoop1Body, lr1A, lr1St, osLoopTail_split, List.append_assoc]

theorem lr1A_flat (cols nhs hbits : ℕ) :
    (lr1A cols nhs hbits ++ osLoopTailA (lr1St cols nhs hbits).2.2.2).all Stmt.flat = true := by
  simp [lr1A, lr1St, osLoopTailA, osResSteps_flat, osBatchPow, osPowSteps_flat, Stmt.flat]

/-- **An iteration of a batches' loop at `x`**: its steps advance the state `chain[x]` over the
batch's queries by `F` (`hst`), so the iteration is `ResIterG`, the loop continuing at `x·g`. -/
theorem res1_stepG {α : Type} {R : QRead α} {C : CallRel} {F : E × E → α → E × E}
    {st : List Stmt × ℕ × ℕ × ℕ} (σ : Val)
    (x N pos chain a b c : E) (hp : (osParams 7).map σ = [x, N, pos, chain, a, b, c])
    (hst : AllOk C rd σ st.1 → ∃ ps, List.Forall₂ (fun j p ↦ R.holds (σ (.n (7 + batchLen))) j p)
      (List.range resBatch) ps ∧
      (σ (.n st.2.1), σ (.n st.2.2.1)) = ps.foldl F (σ (.n (7 + batchLen + 3)), σ (.n (7 + batchLen + 4))))
    (hA : AllOk C rd σ (res1A st ++ osLoopTailA st.2.2.2)) :
    ResIterG R rd F 0 pos chain x ∧ σ (.n (st.2.2.2 + 2)) = x * gen + N ∧
      (.n (st.2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, pos, chain, a, b, c] := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · unfold res1A at hA
    simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      osMul, osLd] at hA
    obtain ⟨⟨⟨hpw, m3, m4, m5, l6, l7⟩, hst'⟩, s1, s2⟩ := hA
    have hP : σ (.n (7 + batchLen)) = pos * gen ^ 0 * x ^ resBatch := by
      rw [m3, osBatchPow_val _ hpw, h0, h2, pow_zero, mul_one]
    have hC : σ (.n (7 + batchLen + 2)) = chain * x ^ 2 := by rw [m5, m4, h3, h0]; ring
    obtain ⟨ps, hF, hv⟩ := hst hst'
    rw [hP] at hF
    rw [hC] at l6 l7 s1 s2
    refine ⟨(σ (.n (7 + batchLen + 3)), σ (.n (7 + batchLen + 4))), ps, hF, l6, l7, ?_, ?_⟩
    · rw [← hv]; exact s1
    · rw [← hv]; exact s2
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3, h4, h5, h6]

/-- `res1_stepG` over the queries' positions. -/
theorem res1_step {C : CallRel} {F : E × E → E → E × E} {st : List Stmt × ℕ × ℕ × ℕ} (σ : Val)
    (x N pos chain a b c : E) (hp : (osParams 7).map σ = [x, N, pos, chain, a, b, c])
    (hst : AllOk C rd σ st.1 → ∃ ps, List.Forall₂ (fun j p ↦ LoadHolds rd (σ (.n (7 + batchLen))) j p)
      (List.range resBatch) ps ∧
      (σ (.n st.2.1), σ (.n st.2.2.1)) = ps.foldl F (σ (.n (7 + batchLen + 3)), σ (.n (7 + batchLen + 4))))
    (hA : AllOk C rd σ (res1A st ++ osLoopTailA st.2.2.2)) :
    ResIterF rd F 0 pos chain x ∧ σ (.n (st.2.2.2 + 2)) = x * gen + N ∧
      (.n (st.2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, pos, chain, a, b, c] :=
  res1_stepG (R := posRead rd) σ x N pos chain a b c hp hst hA

/-- What a call's reads are: the basis row `D` at `bd`, the high part `hsv` at `hs`. -/
structure LrRead (rd : Reader) (cols nhs hbits : ℕ) (bd hs : E) (D : ℕ → E) (hsv : List E) :
    Prop where
  c1 : 1 ≤ cols
  n1 : 1 ≤ nhs
  b3 : hbits ≤ 3
  bn : hbits ≤ cols + 1
  rowD : ∀ s < cols, LoadHolds rd bd s (D s)
  len : hsv.length = nhs
  high : ∀ c < nhs, LoadHolds rd hs c (hsv.getD c 0)

theorem lrLoop1_step (cols nhs hbits : ℕ) {D : ℕ → E} {hsv : List E} (σ : Val)
    (x N pos chain bd hs mu : E) (hp : (osParams 7).map σ = [x, N, pos, chain, bd, hs, mu])
    (hR : LrRead rd cols nhs hbits bd hs D hsv) {C : CallRel}
    (hA : AllOk C rd σ (lr1A cols nhs hbits ++ osLoopTailA (lr1St cols nhs hbits).2.2.2)) :
    ResIter rd (lrP cols D) (lrH cols nhs hbits hsv) 0 pos chain mu x ∧
      σ (.n ((lr1St cols nhs hbits).2.2.2 + 2)) = x * gen + N ∧
      (.n ((lr1St cols nhs hbits).2.2.2 + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, pos, chain, bd, hs, mu] := by
  refine res1_stepG (R := foldRead rd) σ x N pos chain bd hs mu hp (fun hst ↦ ?_) hA
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := hp
  have hD' : ∀ s < cols, LoadHolds rd (σ (.n 4)) (0 + s) (D s) := by
    rw [h4]; intro s hs; rw [Nat.zero_add]; exact hR.rowD s hs
  have hH' : ∀ c < nhs, LoadHolds rd (σ (.n 5)) (0 + c) (hsv.getD c 0) := by
    rw [h5]; intro c hc; rw [Nat.zero_add]; exact hR.high c hc
  obtain ⟨ps, hF, hv⟩ := osResSteps_val hR.c1 hR.n1 hR.b3 hR.bn hD' hR.len hH' _ _ _ _ hst
  refine ⟨ps, hF, ?_⟩
  unfold lr1St
  rw [hv, h6]
  rfl

/-- **The batches' loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`. -/
theorem lrLoop1_sound {cols nhs hbits : ℕ} {name : FnId} (hl : FnIsP P name (osParams 7) (lrLoop1Body cols nhs hbits name))
    {D : ℕ → E} {hsv : List E} {n : ℕ} (hn0 : 0 < n) (hn : n < ordG) (pos chain bd hs mu : E)
    (hR : LrRead rd cols nhs hbits bd hs D hsv)
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, pos, chain, bd, hs, mu] []) :
    ∀ j < n, ResIter rd (lrP cols D) (lrH cols nhs hbits hsv) 0 pos chain mu (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrLoop1Body_split] at hb
  refine loop_guarded (rest := [pos, chain, bd, hs, mu]) hn0 hn rfl
    (loop_sound_flat hf (lr1A_flat cols nhs hbits) hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  exact lrLoop1_step cols nhs hbits σ x (gen ^ n) pos chain bd hs mu hp hR hA

/-! ## The rest's loop -/

/-- The rest's loop's query. -/
def lr2Q (cols nhs hbits : ℕ) : List Stmt × ℕ × ℕ × ℕ :=
  osResQuery 10 4 0 5 0 (lrVo cols) cols nhs hbits 11

/-- The rest's loop's block: the query's inline `residual_query`, then the chains' steps. -/
def lr2Blk (cols nhs hbits : ℕ) : List Stmt :=
  let q := lr2Q cols nhs hbits
  let e := q.2.2.2
  q.1 ⧺
    [osLd e 8 0, osAdd (e + 1) e q.2.1, osMul (e + 2) (e + 1) 6, osLd (e + 2) 8 2,
      osLd (e + 3) 8 1, osAdd (e + 4) (e + 3) q.2.2.1, osLd (e + 5) 9 qFold,
      osAdd (e + 6) (e + 4) (e + 5), osMul (e + 7) (e + 6) 6, osLd (e + 7) 8 3]

/-- A rest's loop's body before its tail, its block `blk` (`resLoop2Body`). -/
def res2A (blk : List Stmt) : List Stmt := [osMul 7 2 0, osMul 8 7 0, osMul 9 3 0, osLd 10 9 0] ⧺ blk

theorem resLoop2Body_split (blk : List Stmt) (e : ℕ) (name : FnId) :
    resLoop2Body blk e name =
      (res2A blk ++ osLoopTailA e) ⧺
        [.callIf (.n (e + 2)) name (.n (e + 4) :: (List.range (7 - 1)).map fun i ↦ .n (i + 1)), .ret []] := by
  simp only [resLoop2Body, res2A, osLoopTail_split, List.append_assoc]

theorem lrLoop2Body_split (cols nhs hbits : ℕ) (name : FnId) :
    lrLoop2Body cols nhs hbits name =
      (res2A (lr2Blk cols nhs hbits) ++ osLoopTailA ((lr2Q cols nhs hbits).2.2.2 + 8)) ⧺
        [.callIf (.n ((lr2Q cols nhs hbits).2.2.2 + 8 + 2)) name
          (.n ((lr2Q cols nhs hbits).2.2.2 + 8 + 4) :: (List.range (7 - 1)).map fun i ↦ .n (i + 1)),
          .ret []] := by
  rw [show lrLoop2Body cols nhs hbits name =
    resLoop2Body (lr2Blk cols nhs hbits) ((lr2Q cols nhs hbits).2.2.2 + 8) name from rfl]
  exact resLoop2Body_split _ _ name

theorem lr2A_flat (cols nhs hbits : ℕ) :
    (res2A (lr2Blk cols nhs hbits) ++ osLoopTailA ((lr2Q cols nhs hbits).2.2.2 + 8)).all Stmt.flat = true := by
  simp [res2A, lr2Blk, lr2Q, osLoopTailA, osResQuery_flat, Stmt.flat]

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
abbrev RestIter (rd : Reader) (P H : E → E) (tail rest mu x : E) : Prop :=
  RestIterG (foldRead rd) rd (resStep P H mu) tail rest x

/-- **An iteration of a rest's loop at `x`**: its block reads the query at value `9`, whose
position is value `10`, and advances the state at `rest·x^2` over it by `F` (`hblk`), so the
iteration is `RestIterG`, the loop continuing at `x·g`. -/
theorem res2_stepG {α : Type} {R : QRead α} {C : CallRel} {F : E × E → α → E × E} {blk : List Stmt}
    {e : ℕ} (σ : Val)
    (x N rest tail a b c : E) (hp : (osParams 7).map σ = [x, N, rest, tail, a, b, c])
    (hblk : LoadHolds rd (σ (.n 9)) 0 (σ (.n 10)) → AllOk C rd σ blk →
      ∃ (s : E × E) (p : α), R.holds (σ (.n 9)) 0 p ∧
        LoadHolds rd (σ (.n 8)) 0 s.1 ∧ LoadHolds rd (σ (.n 8)) 1 s.2 ∧
        LoadHolds rd (σ (.n 8)) 2 (F s p).1 ∧ LoadHolds rd (σ (.n 8)) 3 (F s p).2)
    (hA : AllOk C rd σ (res2A blk ++ osLoopTailA e)) :
    RestIterG R rd F tail rest x ∧ σ (.n (e + 2)) = x * gen + N ∧
      (.n (e + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ = x * gen :: [N, rest, tail, a, b, c] := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · unfold res2A at hA
    simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      osMul, osLd] at hA
    obtain ⟨⟨m0, m1, m2, l3⟩, hb⟩ := hA
    have hT' : σ (.n 9) = tail * x := by rw [m2, h3, h0]
    have hRx : σ (.n 8) = rest * x ^ 2 := by rw [m1, m0, h2, h0]; ring
    obtain ⟨s', p, lp, la, lb, lc, ld⟩ := hblk l3 hb
    rw [hT'] at lp
    rw [hRx] at la lb lc ld
    exact ⟨s', p, lp, la, lb, lc, ld⟩
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3, h4, h5, h6]

/-- `res2_stepG` over the queries' positions: the block advances the state over value `10`. -/
theorem res2_step {C : CallRel} {F : E × E → E → E × E} {blk : List Stmt} {e : ℕ} (σ : Val)
    (x N rest tail a b c : E) (hp : (osParams 7).map σ = [x, N, rest, tail, a, b, c])
    (hblk : AllOk C rd σ blk → ∃ s : E × E, LoadHolds rd (σ (.n 8)) 0 s.1 ∧ LoadHolds rd (σ (.n 8)) 1 s.2 ∧
      LoadHolds rd (σ (.n 8)) 2 (F s (σ (.n 10))).1 ∧ LoadHolds rd (σ (.n 8)) 3 (F s (σ (.n 10))).2)
    (hA : AllOk C rd σ (res2A blk ++ osLoopTailA e)) :
    RestIterF rd F tail rest x ∧ σ (.n (e + 2)) = x * gen + N ∧
      (.n (e + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ = x * gen :: [N, rest, tail, a, b, c] :=
  res2_stepG (R := posRead rd) σ x N rest tail a b c hp
    (fun l3 hb ↦ let ⟨s, h⟩ := hblk hb; ⟨s, σ (.n 10), l3, h⟩) hA

theorem lrLoop2_step (cols nhs hbits : ℕ) {D : ℕ → E} {hsv : List E} (σ : Val)
    (x N rest tail bd hs mu : E) (hp : (osParams 7).map σ = [x, N, rest, tail, bd, hs, mu])
    (hR : LrRead rd cols nhs hbits bd hs D hsv) {C : CallRel}
    (hA : AllOk C rd σ (res2A (lr2Blk cols nhs hbits) ++ osLoopTailA ((lr2Q cols nhs hbits).2.2.2 + 8))) :
    RestIter rd (lrP cols D) (lrH cols nhs hbits hsv) tail rest mu x ∧
      σ (.n ((lr2Q cols nhs hbits).2.2.2 + 8 + 2)) = x * gen + N ∧
      (.n ((lr2Q cols nhs hbits).2.2.2 + 8 + 4) :: (List.range (7 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, rest, tail, bd, hs, mu] := by
  refine res2_stepG (R := foldRead rd) σ x N rest tail bd hs mu hp (fun l3 hb ↦ ?_) hA
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := hp
  simp only [lr2Blk, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_add,
    holds_mul, osLd, osAdd, osMul] at hb
  obtain ⟨hq, la, a1, u1, sa, lb, a2, lf, a3, u2, sb⟩ := hb
  have hD' : ∀ s < cols, LoadHolds rd (σ (.n 4)) (0 + s) (D s) := by
    rw [h4]; intro s hs; rw [Nat.zero_add]; exact hR.rowD s hs
  have hH' : ∀ c < nhs, LoadHolds rd (σ (.n 5)) (0 + c) (hsv.getD c 0) := by
    rw [h5]; intro c hc; rw [Nat.zero_add]; exact hR.high c hc
  obtain ⟨q1, q2⟩ := osResQuery_val hR.c1 hR.n1 hR.b3 hR.bn hD' hR.len hH' hq
  refine ⟨(σ (.n (lr2Q cols nhs hbits).2.2.2), σ (.n ((lr2Q cols nhs hbits).2.2.2 + 3))),
    (σ (.n 10), σ (.n ((lr2Q cols nhs hbits).2.2.2 + 5))), ⟨l3, by simpa using lf⟩, la, lb, ?_, ?_⟩
  · have e : σ (.n ((lr2Q cols nhs hbits).2.2.2 + 2)) =
        (σ (.n (lr2Q cols nhs hbits).2.2.2) + lrP cols D (σ (.n 10))) * mu := by
      rw [u1, a1, h6]; unfold lrP lr2Q; rw [q1]
    simp only [resStep]; rw [← e]; exact sa
  · have e : σ (.n ((lr2Q cols nhs hbits).2.2.2 + 7)) =
        (σ (.n ((lr2Q cols nhs hbits).2.2.2 + 3)) + lrH cols nhs hbits hsv (σ (.n 10)) +
          σ (.n ((lr2Q cols nhs hbits).2.2.2 + 5))) * mu := by
      rw [u2, a3, a2, h6]; unfold lrH lr2Q; rw [q2]
    simp only [resStep]; rw [← e]; exact sb

/-- **The rest's loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`. -/
theorem lrLoop2_sound {cols nhs hbits : ℕ} {name : FnId} (hl : FnIsP P name (osParams 7) (lrLoop2Body cols nhs hbits name))
    {D : ℕ → E} {hsv : List E} {n : ℕ} (hn0 : 0 < n) (hn : n < ordG) (rest tail bd hs mu : E)
    (hR : LrRead rd cols nhs hbits bd hs D hsv)
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, rest, tail, bd, hs, mu] []) :
    ∀ j < n, RestIter rd (lrP cols D) (lrH cols nhs hbits hsv) tail rest mu (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrLoop2Body_split] at hb
  refine loop_guarded (rest := [rest, tail, bd, hs, mu]) hn0 hn rfl
    (loop_sound_flat hf (lr2A_flat cols nhs hbits) hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  exact lrLoop2_step cols nhs hbits σ x (gen ^ n) rest tail bd hs mu hp hR hA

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

/-! ## `level_residual` -/

/-- `level_residual`'s body but its return. -/
def lrBodyA (l1 l2 : FnId) : List Stmt :=
  [osMul 6 4 5, osCst 7 (gw 1), osMul 8 6 7, osMul 9 8 8, .atom (.hint (.allocDyn (.n 10) (.n 9))),
    osCst 11 (word 0 0), osLd 11 10 0, osCst 12 (word 0 0), osLd 12 10 1] ⧺
    osLoopCallR l1 0 4 [0, 10, 1, 2, 3] 13 ⧺
    [osMul 16 4 4, osMul 17 10 16] ⧺ (osPowSteps 4 (osPowDigits resBatch) 4 18).1 ⧺
    [osMul (18 + osPowLen resBatch) 0 (osPowSteps 4 (osPowDigits resBatch) 4 18).2] ⧺
    osLoopCallR l2 0 5 [17, 18 + osPowLen resBatch, 1, 2, 3] (18 + osPowLen resBatch + 1) ⧺
    [osMul (18 + osPowLen resBatch + 4) 5 5, osMul (18 + osPowLen resBatch + 5) 17 (18 + osPowLen resBatch + 4),
      osLd (18 + osPowLen resBatch + 6) (18 + osPowLen resBatch + 5) 0,
      osLd (18 + osPowLen resBatch + 7) (18 + osPowLen resBatch + 5) 1]

theorem lrBody_split (l1 l2 : FnId) :
    lrBody l1 l2 = lrBodyA l1 l2 ⧺
      [.ret [.n (18 + osPowLen resBatch + 6), .n (18 + osPowLen resBatch + 7)]] := by
  simp [lrBody, lrBodyA, resBodyA, List.append_assoc]

theorem lrBodyA_flat (l1 l2 : FnId) : (lrBodyA l1 l2).all Stmt.flat = true := by
  simp [lrBodyA, osLoopCallR, Stmt.flat, osPowSteps_flat]

theorem lrBodyA_eq (l1 l2 : FnId) :
    lrBodyA l1 l2 = resBodyA (osCst 12 (word 0 0)) l1 l2 ⧺
      [osLd (18 + osPowLen resBatch + 7) (18 + osPowLen resBatch + 5) 1] := by
  simp [lrBodyA, resBodyA, List.append_assoc]

theorem resBodyA_flat (z : Stmt) (hz : Stmt.flat z = true) (l1 l2 : FnId) : (resBodyA z l1 l2).all Stmt.flat = true := by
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
  have hg0 : gw 0 = 1 := by rw [gw_eq (by decide), pow_zero]
  intro hne
  have := hcall (by rw [gsum, g0, hn, hg0]; exact hne)
  rw [g3, hn, hg0] at this
  simpa [List.map_map] using this

/-- **`resBodyA`, soundly**: at `g^(q / resBatch)`, `g^(q % resBatch)` (values `4, 5`), its loops advancing the
state by `F` (`hl1`, `hl2`) over the `q` queries at value `0`, from `0` and value `12`: the first value returned,
`σ (k + 6)`, and the second at cell `1` of `σ (k + 5)`. -/
theorem resBodyG_sound {α : Type} {R : QRead α} {z : Stmt} {l1 l2 : FnId} {F : E × E → α → E × E}
    {σ : Val} {q : ℕ} {Pos : ℕ → α}
    (hq8 : resBatch ≤ q) (hqo : q < ordG)
    (h4 : σ (.n 4) = gen ^ (q / resBatch)) (h5 : σ (.n 5) = gen ^ (q % resBatch))
    (hPos : ∀ i < q, R.holds (σ (.n 0)) i (Pos i))
    (hl1 : ∀ n, 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l1 [1, gen ^ n, σ (.n 0), σ (.n 10), σ (.n 1), σ (.n 2), σ (.n 3)] []) →
      ∀ j < n, ResIterG R rd F 0 (σ (.n 0)) (σ (.n 10)) (gen ^ j))
    (hl2 : ∀ n (rest tail : E), 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l2 [1, gen ^ n, rest, tail, σ (.n 1), σ (.n 2), σ (.n 3)] []) →
      ∀ j < n, RestIterG R rd F tail rest (gen ^ j))
    (hok : AllOk (P.Rel rd) rd σ (resBodyA z l1 l2)) :
    σ (.n (18 + osPowLen resBatch + 6)) = (((List.range q).map Pos).foldl F (0, σ (.n 12))).1 ∧
      LoadHolds rd (σ (.n (18 + osPowLen resBatch + 5))) 1 (((List.range q).map Pos).foldl F (0, σ (.n 12))).2 := by
  set nb := q / resBatch with hnb
  set r := q % resBatch with hr
  have hnb0 : 0 < nb := Nat.div_pos hq8 (by decide)
  have hnbo : nb < ordG := lt_of_le_of_lt (Nat.div_le_self _ _) hqo
  have hr8 : r < resBatch := Nat.mod_lt _ (by decide)
  have hro : r < ordG := lt_of_lt_of_le hr8 (by unfold ordG; norm_num)
  have hPos' : ∀ i < resBatch * nb, R.holds (σ (.n 0)) (0 + i) (Pos i) := by
    intro i hi; rw [Nat.zero_add]; exact hPos i (lt_of_lt_of_le hi (Nat.mul_div_le q resBatch))
  simp only [resBodyA, allOk_append] at hok
  obtain ⟨⟨⟨⟨⟨⟨hA, hL1⟩, hM⟩, hpwo⟩, hT⟩, hL2⟩, hE⟩ := hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, holds_load, holds_mul,
    osCst, osLd, osMul] at hA hM hT hE
  obtain ⟨-, -, -, -, -, c11, z0, -, z1⟩ := hA
  rw [c11, word_zero] at z0
  -- the batches
  have hit := hl1 nb hnb0 hnbo (fun hne ↦ by simpa using osLoopCallR0_val h4 hL1 hne)
  obtain ⟨e0, e1⟩ := resChainG (a0 := (0, σ (.n 12))) hPos' z0 z1 hit nb le_rfl
  -- the rest
  obtain ⟨m16, m17⟩ := hM
  have h17 : σ (.n 17) = σ (.n 10) * gen ^ (2 * nb) := by rw [m17, m16, h4, ← pow_add]; ring_nf
  have hpow := osPowSteps_val (rd := rd) 4 (osPowDigits resBatch) 4 18 1 (by rw [pow_one]) hpwo
  rw [batch_digits] at hpow
  have htail : σ (.n (18 + osPowLen resBatch)) = σ (.n 0) * gen ^ (resBatch * nb) := by
    rw [hT, hpow, h4, ← pow_mul, Nat.mul_comm nb]
  have hq : resBatch * nb + r = q := by rw [hnb, hr]; exact Nat.div_add_mod q resBatch
  have hPt : ∀ i < r, R.holds (σ (.n (18 + osPowLen resBatch))) i (Pos (resBatch * nb + i)) := by
    intro i hi
    rw [htail, R.shift]
    exact hPos _ (by omega)
  set a8 := ((List.range (resBatch * nb)).map Pos).foldl F (0, σ (.n 12)) with ha8
  have s0 : LoadHolds rd (σ (.n 17)) 0 a8.1 := by rw [h17, loadHolds_mul_gen_pow]; simpa using e0
  have s1 : LoadHolds rd (σ (.n 17)) 1 a8.2 := by rw [h17, loadHolds_mul_gen_pow]; simpa using e1
  have hit2 : ∀ j < r, RestIterG R rd F (σ (.n (18 + osPowLen resBatch))) (σ (.n 17)) (gen ^ j) :=
    fun j hj ↦ hl2 r _ _ (by omega) hro (fun hne ↦ by simpa using osLoopCallR0_val h5 hL2 hne) j hj
  obtain ⟨f0, f1⟩ := restChainG (Pos := fun i ↦ Pos (resBatch * nb + i)) hPt s0 s1 hit2 r le_rfl
  obtain ⟨m25, m26, r27⟩ := hE
  have h26 : σ (.n (18 + osPowLen resBatch + 5)) = σ (.n 17) * gen ^ (2 * r) := by
    rw [m26, m25, h5, ← pow_add]; ring_nf
  have hfold : ((List.range q).map Pos).foldl F (0, σ (.n 12)) =
      ((List.range r).map fun i ↦ Pos (resBatch * nb + i)).foldl F a8 := by
    rw [ha8, ← List.foldl_append, ← hq, List.range_add, List.map_append, List.map_map]
    rfl
  rw [h26, loadHolds_mul_gen_pow] at r27
  rw [hfold, h26, loadHolds_mul_gen_pow]
  exact ⟨loadHolds_unique r27 (by simpa using f0), by simpa using f1⟩

/-- `resBodyG_sound` over the queries' positions. -/
theorem resBody_sound {z : Stmt} {l1 l2 : FnId} {F : E × E → E → E × E} {σ : Val} {q : ℕ} {Pos : ℕ → E}
    (hq8 : resBatch ≤ q) (hqo : q < ordG)
    (h4 : σ (.n 4) = gen ^ (q / resBatch)) (h5 : σ (.n 5) = gen ^ (q % resBatch))
    (hPos : ∀ i < q, LoadHolds rd (σ (.n 0)) i (Pos i))
    (hl1 : ∀ n, 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l1 [1, gen ^ n, σ (.n 0), σ (.n 10), σ (.n 1), σ (.n 2), σ (.n 3)] []) →
      ∀ j < n, ResIterF rd F 0 (σ (.n 0)) (σ (.n 10)) (gen ^ j))
    (hl2 : ∀ n (rest tail : E), 0 < n → n < ordG →
      (1 + gen ^ n ≠ 0 → P.Rel rd l2 [1, gen ^ n, rest, tail, σ (.n 1), σ (.n 2), σ (.n 3)] []) →
      ∀ j < n, RestIterF rd F tail rest (gen ^ j))
    (hok : AllOk (P.Rel rd) rd σ (resBodyA z l1 l2)) :
    σ (.n (18 + osPowLen resBatch + 6)) = (((List.range q).map Pos).foldl F (0, σ (.n 12))).1 ∧
      LoadHolds rd (σ (.n (18 + osPowLen resBatch + 5))) 1 (((List.range q).map Pos).foldl F (0, σ (.n 12))).2 :=
  resBodyG_sound (R := posRead rd) hq8 hqo h4 h5 hPos hl1 hl2 hok

/-- **`level_residual`, soundly**: a call of a specialization whose body is `lrBody l1 l2` and
whose loops are the templates, at `g^(q / resBatch)`, `g^(q % resBatch)`, establishes
`MeaningLevelResidual`. -/
theorem lr_sound {name l1 l2 : FnId} {q cols nhs hbits : ℕ}
    (hf : FnIsP P name (osParams 6) (lrBody l1 l2))
    (hl1 : FnIsP P l1 (osParams 7) (lrLoop1Body cols nhs hbits l1))
    (hl2 : FnIsP P l2 (osParams 7) (lrLoop2Body cols nhs hbits l2))
    (hq8 : resBatch ≤ q) (hqo : q < ordG) (hcols : 1 ≤ cols) (hnhs : 1 ≤ nhs) (hb3 : hbits ≤ 3)
    (hbn : hbits ≤ cols + 1)
    {args rets : List E} (hBg : args.getD 4 0 = gen ^ (q / resBatch))
    (hRg : args.getD 5 0 = gen ^ (q % resBatch)) (hrel : P.Rel rd name args rets) :
    MeaningLevelResidual q cols nhs hbits rd args rets := by
  intro D hsv Pos Fold hD hlen hH hPos hFold
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp hrel
  rw [hfind] at hf'
  cases hf'
  rw [hps] at hp
  have ha : ∀ i < 6, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  have hR : LrRead rd cols nhs hbits (σ (.n 1)) (σ (.n 2)) D hsv :=
    ⟨hcols, hnhs, hb3, hbn, by rw [ha 1 (by decide)]; exact hD, hlen,
      by rw [ha 2 (by decide)]; exact hH⟩
  rw [hb, lrBody_split, holdsList_flat_ret _ (lrBodyA_flat l1 l2)] at hh
  obtain ⟨hok, hret⟩ := hh
  rw [lrBodyA_eq, allOk_append] at hok
  obtain ⟨hok, hE⟩ := hok
  have hz : σ (.n 12) = 0 := by
    have h := hok (osCst 12 (word 0 0)) (by simp [resBodyA])
    simp only [osCst, stmtOk_atom, holds_const] at h
    rw [h, word_zero]
  have h4 : σ (.n 4) = gen ^ (q / resBatch) := by rw [ha 4 (by decide)]; exact hBg
  have h5 : σ (.n 5) = gen ^ (q % resBatch) := by rw [ha 5 (by decide)]; exact hRg
  obtain ⟨e6, e7⟩ := resBodyG_sound (R := foldRead rd)
    (F := resStep (lrP cols D) (lrH cols nhs hbits hsv) (σ (.n 3))) (Pos := fun i ↦ (Pos i, Fold i)) hq8 hqo h4 h5
    (fun i hi ↦ by rw [ha 0 (by decide)]; exact ⟨hPos i hi, hFold i hi⟩)
    (fun n hn0 hn hg ↦ lrLoop1_sound hl1 hn0 hn _ _ _ _ _ hR hg)
    (fun n _ _ hn0 hn hg ↦ lrLoop2_sound hl2 hn0 hn _ _ _ _ _ hR hg) hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at hE
  rw [← hret]
  simp only [List.map_cons, List.map_nil]
  rw [e6, loadHolds_unique hE e7, hz, ha 3 (by decide)]
  rfl

end
end LeanVM.Guest.Functions.Whir
