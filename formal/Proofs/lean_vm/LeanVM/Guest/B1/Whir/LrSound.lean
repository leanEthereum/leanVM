/-
  LeanVM.Guest.B1.Whir.LrSound

  `level_residual` (a level's residual chains at the terminal point: the batches' loop, then the
  rest's), soundly.
-/

module

public import LeanVM.Guest.B1.Whir.ResLoop
public import LeanVM.Guest.B1.Whir.HelperT
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.DataSpecP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `level_residual`, soundly

`MeaningLevelResidual q cols`: on `[queries, row_d, lam_inv, g^(q / resBatch), g^(q % resBatch)]`,
for the basis row `D` at `row_d` and the queries' positions `Pos` and rows' folds `Fold` at
`queries`, the returns are the two chains `h ← (h + P(p))·μ`, `hh ← (hh + f)·μ`, `μ = lam_inv`, over
the `q` queries from `0, 0` (`resFold`, `lrP`). `lr_sound`: a call of a specialization whose body and
loops are the templates (`lrBody`, `lrLoop1Body`, `lrLoop2Body`) establishes it (`resBodyG_sound`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- The vanishing tables' offset of `cols` message columns. -/
abbrev lrVo (cols : ℕ) : ℕ := cols * (cols + 1) / 2

/-- A query's residual product over `cols` columns, the basis row `D`. -/
def lrP (cols : ℕ) (D : ℕ → E) (x : E) : E := residualProd (osVals (lrVo cols) cols) x D cols

/-- **What `level_residual__L{cols}` establishes** at `q` queries on
`[queries, row_d, lam_inv, g^(q / resBatch), g^(q % resBatch)]`. -/
def MeaningLevelResidual (q cols : ℕ) (rd : Reader) (args rets : List E) : Prop :=
  ∀ (D : ℕ → E) (Pos Fold : ℕ → E),
    (∀ s < cols, LoadHolds rd (args.getD 1 0) s (D s)) →
    (∀ i < q, LoadHolds rd (args.getD 0 0) i (Pos i)) →
    (∀ i < q, LoadHolds rd (args.getD 0 0) (qFold + i) (Fold i)) →
    rets = [(resFold (lrP cols D) (args.getD 2 0) (0, 0) ((List.range q).map fun i ↦ (Pos i, Fold i))).1,
      (resFold (lrP cols D) (args.getD 2 0) (0, 0) ((List.range q).map fun i ↦ (Pos i, Fold i))).2]

/-! ## The batches' loop -/

/-- **The batches' loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`, the basis
row `D` at `bd`. -/
theorem lrLoop1_sound {cols : ℕ} {name : FnId} (hl : FnIsP P name (osParams 6) (lrLoop1Body cols name))
    (hcols : 1 ≤ cols) {n : ℕ} (hn0 : 0 < n) (hn : n < ordG) (pos chain bd mu : E) {D : ℕ → E}
    (hD : ∀ s < cols, LoadHolds rd bd s (D s))
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, pos, chain, bd, mu] []) :
    ∀ j < n, ResIter rd (lrP cols D) 0 pos chain mu (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrLoop1Body, resLoop1Body_split] at hb
  have hflat : (res1A 6 (osResSteps (6 + batchLen) 4 0 (cols * (cols + 1) / 2) cols 5 (List.range resBatch)
      (6 + batchLen + 3) (6 + batchLen + 4) (6 + batchLen + 5)) ++
      osLoopTailA (osResSteps (6 + batchLen) 4 0 (cols * (cols + 1) / 2) cols 5 (List.range resBatch)
        (6 + batchLen + 3) (6 + batchLen + 4) (6 + batchLen + 5)).2.2.2).all Stmt.flat = true := by
    simp [res1A, osBatchPow, osPowSteps_flat, Stmt.flat, osLoopTailA, osResSteps_flat]
  refine loop_guarded (rest := [pos, chain, bd, mu]) hn0 hn rfl (loop_sound_flat hf hflat hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  have hp' := hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp'
  obtain ⟨-, -, -, -, h4, h5⟩ := hp'
  refine res1_stepG (R := foldRead rd) σ x (gen ^ n) pos chain [bd, mu] hp (fun hst ↦ ?_) hA
  obtain ⟨qs, hF, hv⟩ := osResSteps_val (σ := σ) hcols (D := D)
    (fun s hs ↦ by rw [h4, Nat.zero_add]; exact hD s hs) _ _ _ _ hst
  exact ⟨qs, hF, by rw [hv, resFold, h5]; rfl⟩

/-! ## The rest's loop -/

/-- The rest's loop's body before its tail (`lrLoop2Body`). -/
def lr2A (cols : ℕ) : List Stmt :=
  let q := osResQuery 10 4 0 (cols * (cols + 1) / 2) cols 11
  let e := q.2.2
  [osMul 6 2 0, osMul 7 6 0, osMul 8 3 0, osLd 9 7 0, osLd 10 8 0] ⧺ q.1 ⧺
    [osAdd e 9 q.2.1, osMul (e + 1) e 5, osLd (e + 1) 7 2, osLd (e + 2) 7 1, osLd (e + 3) 8 qFold,
      osAdd (e + 4) (e + 2) (e + 3), osMul (e + 5) (e + 4) 5, osLd (e + 5) 7 3]

/-- The value after `lr2A`. -/
def lr2E (cols : ℕ) : ℕ := (osResQuery 10 4 0 (cols * (cols + 1) / 2) cols 11).2.2 + 6

theorem lrLoop2Body_split (cols : ℕ) (name : FnId) :
    lrLoop2Body cols name = (lr2A cols ++ osLoopTailA (lr2E cols)) ⧺
      [.callIf (.n (lr2E cols + 2)) name (.n (lr2E cols + 4) :: (List.range (6 - 1)).map fun i ↦ .n (i + 1)),
        .ret []] := by
  simp only [lrLoop2Body, lr2A, lr2E, osLoopTail_split, List.append_assoc]

/-- **The rest's loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`, the basis
row `D` at `bd`. -/
theorem lrLoop2_sound {cols : ℕ} {name : FnId} (hl : FnIsP P name (osParams 6) (lrLoop2Body cols name))
    (hcols : 1 ≤ cols) {n : ℕ} (hn0 : 0 < n) (hn : n < ordG) (rest tail bd mu : E) {D : ℕ → E}
    (hD : ∀ s < cols, LoadHolds rd bd s (D s))
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, rest, tail, bd, mu] []) :
    ∀ j < n, RestIter rd (lrP cols D) tail rest mu (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrLoop2Body_split] at hb
  have hflat : (lr2A cols ++ osLoopTailA (lr2E cols)).all Stmt.flat = true := by
    simp [lr2A, osLoopTailA, Stmt.flat, osResQuery_flat]
  refine loop_guarded (rest := [rest, tail, bd, mu]) hn0 hn rfl (loop_sound_flat hf hflat hb ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  have hp' := hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp'
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp'
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · unfold lr2A at hA
    simp only [allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      holds_add, osMul, osLd, osAdd] at hA
    obtain ⟨⟨⟨m6, m7, m8, l9, l10⟩, hq⟩, a0, m1, s1, l2, l3, a4, m5, s5⟩ := hA
    have hP := osResQuery_val (σ := σ) (C := P.Rel rd) hcols (D := D)
      (fun s hs ↦ by rw [h4, Nat.zero_add]; exact hD s hs) hq
    have hR : σ (.n 7) = rest * x ^ 2 := by rw [m7, m6, h2, h0]; ring
    have hTl : σ (.n 8) = tail * x := by rw [m8, h3, h0]
    rw [hR] at l9 s1 l2 s5
    rw [hTl] at l10 l3
    refine ⟨(σ (.n 9), _), (σ (.n 10), _), ⟨l10, by rw [Nat.add_zero]; exact l3⟩, l9, l2, ?_, ?_⟩
    · simp only [resStep, lrP]; rw [← h5, ← hP, ← a0, ← m1]; exact s1
    · simp only [resStep]; rw [← h5, ← a4, ← m5]; exact s5
  · rw [List.map_cons, t4, h0, params_tail hp]

/-! ## `level_residual` -/

/-- **`level_residual`, soundly**: a call of a specialization whose body is `lrBody loop1 loop2`, its
loops the templates, at `resBatch ≤ q < ord g` queries, `g^(q / resBatch)`, `g^(q % resBatch)` its
last arguments, establishes `MeaningLevelResidual`. -/
theorem lr_sound {name l1 l2 : FnId} {cols q : ℕ}
    (hf : FnIsP P name (osParams 5) (lrBody l1 l2)) (hl1 : FnIsP P l1 (osParams 6) (lrLoop1Body cols l1))
    (hl2 : FnIsP P l2 (osParams 6) (lrLoop2Body cols l2)) (hcols : 1 ≤ cols) (hq8 : resBatch ≤ q)
    (hqo : q < ordG) {args rets : List E} (h3 : args.getD 3 0 = gen ^ (q / resBatch))
    (h4 : args.getD 4 0 = gen ^ (q % resBatch)) (h : P.Rel rd name args rets) :
    MeaningLevelResidual q cols rd args rets := by
  intro D Pos Fold hD hPos hFold
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp h
  rw [hfind] at hf'
  cases hf'
  rw [hps] at hp
  have ha : ∀ i < 5, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  have hflat : (resBodyA 5 (osCst 11 (word 0 0)) l1 l2 ++
      [osLd (resEnd 5 + 1) (resEnd 5 - 1) 1]).all Stmt.flat = true := by
    rw [List.all_append, resBodyA_flat 5 _ rfl]; rfl
  rw [hb, lrBody, show ∀ (l : List Stmt) (x y : Stmt), l ++ [x, y] = (l ++ [x]) ++ [y] from
    fun _ _ _ ↦ by simp, holdsList_flat_ret _ hflat] at hh
  obtain ⟨hok, hret⟩ := hh
  rw [allOk_append] at hok
  obtain ⟨hok, hlast⟩ := hok
  have hra : resArgs σ 5 = [σ (.n 1), σ (.n 2)] := rfl
  have hD' : ∀ s < cols, LoadHolds rd (σ (.n 1)) s (D s) := by rw [ha 1 (by native_decide)]; exact hD
  have hz : σ (.n (5 + 6)) = 0 := by
    have h11 := hok (osCst 11 (word 0 0)) (by simp [resBodyA])
    simp only [osCst, stmtOk_atom, holds_const] at h11
    rw [h11, word_zero]
  obtain ⟨e0, e1⟩ := resBodyG_sound (R := foldRead rd) (np := 5) (F := resStep (lrP cols D) (σ (.n 2)))
    (Pos := fun i ↦ (Pos i, Fold i)) (by native_decide) hq8 hqo
    (show σ (.n 3) = _ by rw [ha 3 (by native_decide)]; exact h3) (show σ (.n 4) = _ by rw [ha 4 (by native_decide)]; exact h4)
    (fun i hi ↦ by rw [ha 0 (by native_decide)]; exact ⟨hPos i hi, hFold i hi⟩)
    (fun m hm0 hm hg ↦ lrLoop1_sound hl1 hcols hm0 hm _ _ _ _ hD' (by rwa [hra] at hg))
    (fun m _ _ hm0 hm hg ↦ lrLoop2_sound hl2 hcols hm0 hm _ _ _ _ hD' (by rwa [hra] at hg)) hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at hlast
  rw [← hret]
  simp only [List.map_cons, List.map_nil]
  rw [e0, loadHolds_unique hlast e1, hz, ha 2 (by native_decide)]
  rfl

end
end LeanVM.Guest.B1.Whir
