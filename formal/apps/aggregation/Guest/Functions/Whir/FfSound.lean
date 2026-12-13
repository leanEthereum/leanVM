/-
  Guest.Functions.Whir.FfSound

  `final_folds` (the final level's queries' folds against the final lane), soundly.
-/

module

public import Guest.Functions.Whir.LrSound
public import Guest.Functions.Opening.NovelEval
import Guest.StmtsAppend
import Guest.Value.FieldBits
import Mathlib.Data.List.GetD

/-!
# `final_folds`, soundly

`final_folds(queries, hs, n_g)` at a final level of `mu` columns, whose lane has `nhs` coefficients
of `hbits` index bits, runs one iteration a query, `n_g = g^n` of them: it reads the query's
position `x`, walks the chain `W_0 = x`, `W_(i+1) = W_i·(W_i + VALS[vo + i])` over `i < mu`
(`residualChain`, `vo = mu(mu+1)/2`), and asserts that the query's fold cell holds `novel_eval` of
the coefficients at `hs` over the chain (`ffVal`).

* `MeaningFinalFolds mu nhs hbits`: on `[queries, hs, g^n]`, every query's fold cell holds `ffVal`
  at its position;
* `ff_sound`: a call of a specialization whose body and loop are the templates (`ffBody`,
  `ffLoopBody`) establishes it;
* `ffVal_eq_novelEval`: at a position `x = eOfNat q`, with the coefficients carrying the
  normalizers, `ffVal` is the verifier's `novelEval` at `subspaceAt mu q`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters Pcs.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-- The final lane at the position word `x`, as `final_folds` evaluates it: `novel_eval` of the
coefficients `hsv` over the chain from `x`. -/
def ffVal (mu nhs hbits : ℕ) (hsv : List E) (x : E) : E :=
  novelSum hsv (residualChain (osVals (lrVo mu) mu) x) nhs hbits

/-- **What `final_folds__L{mu}_L{nhs}_L{hbits}` establishes** on `[queries, hs, g^n]`, the
coefficients `hsv` at `hs`: every query's fold is the final lane at its position. -/
def MeaningFinalFolds (mu nhs hbits : ℕ) (rd : Reader) (args _rets : List E) : Prop :=
  ∀ n, 0 < n → n < ordG → args.getD 2 0 = gen ^ n → ∀ hsv : List E, hsv.length = nhs →
    (∀ c < nhs, LoadHolds rd (args.getD 1 0) c (hsv.getD c 0)) →
    ∀ s < n, ∃ x, LoadHolds rd (args.getD 0 0) s x ∧
      LoadHolds rd (args.getD 0 0) (qFold + s) (ffVal mu nhs hbits hsv x)

/-- **The final check against the verifier**: at the position `q`, with the vanishing values the
subspace roots and coefficient `c` of `hsv` carrying its normalizer, `ffVal` is `novelEval` of the
lane `cs` at `subspaceAt mu q`. -/
theorem ffVal_eq_novelEval {mu : ℕ} (hmu : mu < 64) (q : K) (cs hsv : List E)
    (hv : ∀ i < mu, (osVals (lrVo mu) mu).getD i 0 = ofK ((subspaceRoots mu).getD i 0))
    (hn : cs.length ≤ 2 ^ (mu + 1)) (hlen : hsv.length = cs.length)
    (hhs : ∀ c < cs.length, hsv.getD c 0 = cs.getD c 0 * ofK (hsNorm mu (mu + 1) c)) :
    ffVal mu cs.length (mu + 1) hsv (ofK q) = novelEval cs (subspaceAt mu q) := by
  rw [ffVal, novelSum_eq_novelEval_mul hmu le_rfl q cs hsv 1 hn hlen _
    (fun i hi ↦ residualChain_vanishing q _ hv i (by omega))
    (fun c hc ↦ by rw [mul_one]; exact hhs c hc), one_mul]

/-! ## The chain -/

/-- **The chain's block** from the vanishing value `t` with `f = n - t` steps left, the chain so
far at `ch` (`W_t`) and the values so far `ws` (`W_0 .. W_t`): after it the values are
`W_0 .. W_n`. -/
theorem ffChain_sound {C : CallRel} {σ : Val} {vo n : ℕ} {x : E} :
    ∀ (f t ch : ℕ) (ws : List ℕ) (k : ℕ), t + f = n →
      σ (.n ch) = residualChain (osVals vo n) x t → ws.length = t + 1 →
      (∀ i < ws.length, σ (.n (ws.getD i 0)) = residualChain (osVals vo n) x i) →
      AllOk C rd σ (ffChain vo f t ch ws k).1 →
      (ffChain vo f t ch ws k).2.1.length = n + 1 ∧
        ∀ i < n + 1, σ (.n ((ffChain vo f t ch ws k).2.1.getD i 0)) = residualChain (osVals vo n) x i
  | 0, t, ch, ws, k, htf, _, hwl, hws, _ => by
    obtain rfl : t = n := by omega
    exact ⟨hwl, fun i hi ↦ hws i (by omega)⟩
  | f + 1, t, ch, ws, k, htf, hch, hwl, hws, hok => by
    simp only [ffChain] at hok ⊢
    rw [allOk_append] at hok
    obtain ⟨hA, hR⟩ := hok
    simp only [allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds] at hA
    obtain ⟨c0, c1, c2⟩ := hA
    have hstep : σ (.n (k + 2)) = residualChain (osVals vo n) x (t + 1) := by
      rw [c2, c1, c0, hch, residualChain, osVals_getD (by omega)]
    refine ffChain_sound f (t + 1) (k + 2) (ws ++ [k + 2]) (k + 3) (by omega) hstep (by simp [hwl])
      (fun i hi ↦ ?_) hR
    rcases Nat.lt_or_ge i ws.length with hi' | hi'
    · rw [List.getD_append _ _ _ _ hi']; exact hws i hi'
    · obtain rfl : i = ws.length := by
        rw [List.length_append, List.length_singleton] at hi; omega
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, hstep, hwl]

/-! ## The loop -/

theorem ffLoopBody_split (mu nhs hbits : ℕ) (name : FnId) :
    ffLoopBody mu nhs hbits name =
      (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2) ⧺
        [.callIf (.n ((ffNe mu nhs hbits).2.2 + 2)) name
          (.n ((ffNe mu nhs hbits).2.2 + 4) :: (List.range (4 - 1)).map fun i ↦ .n (i + 1)),
          .ret []] := by
  simp only [ffLoopBody, osLoopTail_split, List.append_assoc]

theorem ffChain_flat (vo : ℕ) : ∀ (f t ch : ℕ) (ws : List ℕ) (k : ℕ),
    (ffChain vo f t ch ws k).1.all Stmt.flat = true
  | 0, _, _, _, _ => rfl
  | f + 1, t, ch, ws, k => by
    simp [ffChain, Stmt.flat, ffChain_flat vo f]

theorem ffLoopA_flat (mu nhs hbits : ℕ) :
    (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2).all Stmt.flat = true := by
  have hne : (ffNe mu nhs hbits).1.all Stmt.flat = true := by
    unfold ffNe osNovelEval
    split_ifs <;> simp [Stmt.flat, osNovelLevels_flat]
  simp [ffLoopA, ffC, osLoopTailA, Stmt.flat, ffChain_flat, hne]

/-- **The loop's `novel_eval`** over its chain is `ffVal` at the position, value `5`. -/
theorem ffNe_val {mu nhs hbits : ℕ} (hnhs : 1 ≤ nhs) (hb : hbits ≤ mu + 1) {hsv : List E}
    (hlen : hsv.length = nhs) {C : CallRel} {σ : Val}
    (hH : ∀ c < nhs, LoadHolds rd (σ (.n 3)) (0 + c) (hsv.getD c 0))
    (hc : AllOk C rd σ (ffC mu).1) (hne : AllOk C rd σ (ffNe mu nhs hbits).1) :
    σ (.n (ffNe mu nhs hbits).2.1) = ffVal mu nhs hbits hsv (σ (.n 5)) := by
  obtain ⟨-, hws⟩ := ffChain_sound (x := σ (.n 5)) (n := mu) mu 0 5 [5] 6 (by omega) rfl rfl
    (fun i hi ↦ by obtain rfl : i = 0 := by simpa using hi
                   rfl) hc
  exact (osNovelEval_sound hnhs hlen hH hne).trans (novelSum_congr _ _ _ fun j hj ↦ hws j (by omega))

/-- **One iteration of the loop at `x`**: the query at `queries·x` has a position whose `ffVal` its
fold cell holds. -/
def FfIter (rd : Reader) (mu nhs hbits : ℕ) (hsv : List E) (queries x : E) : Prop :=
  ∃ p, LoadHolds rd (queries * x) 0 p ∧ LoadHolds rd (queries * x) qFold (ffVal mu nhs hbits hsv p)

theorem ffLoop_step (mu nhs hbits : ℕ) (hnhs : 1 ≤ nhs) (hb : hbits ≤ mu + 1) {hsv : List E}
    (hlen : hsv.length = nhs) {C : CallRel} (σ : Val) (x N Q hs : E)
    (hp : (osParams 4).map σ = [x, N, Q, hs]) (hH : ∀ c < nhs, LoadHolds rd hs c (hsv.getD c 0))
    (hA : AllOk C rd σ (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2)) :
    FfIter rd mu nhs hbits hsv Q x ∧ σ (.n ((ffNe mu nhs hbits).2.2 + 2)) = x * gen + N ∧
      (.n ((ffNe mu nhs hbits).2.2 + 4) :: (List.range (4 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, Q, hs] := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨?_, by rw [t2, h0, h1], ?_⟩
  · simp only [ffLoopA, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul,
      holds_load, osMul, osLd] at hA
    obtain ⟨⟨m4, l5⟩, hc, lf, hne, heq⟩ := hA
    have h4 : σ (.n 4) = Q * x := by rw [m4, h2, h0]
    have hH' : ∀ c < nhs, LoadHolds rd (σ (.n 3)) (0 + c) (hsv.getD c 0) := by
      rw [h3]; intro c hc; rw [Nat.zero_add]; exact hH c hc
    have hfold : σ (.n (ffC mu).2.2) = ffVal mu nhs hbits hsv (σ (.n 5)) :=
      (e_add_eq_zero_iff.mp heq).trans (ffNe_val hnhs hb hlen hH' hc hne)
    rw [h4] at l5 lf
    rw [hfold] at lf
    exact ⟨σ (.n 5), l5, lf⟩
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3]

/-- **The loop, soundly**: entered from `1` with the bound `g^n`, `0 < n < ord g`. -/
theorem ffLoop_sound {mu nhs hbits : ℕ} {name : FnId}
    (hl : FnIsP P name (osParams 4) (ffLoopBody mu nhs hbits name)) (hnhs : 1 ≤ nhs)
    (hb : hbits ≤ mu + 1) {hsv : List E} (hlen : hsv.length = nhs) {n : ℕ} (hn0 : 0 < n)
    (hn : n < ordG) (Q hs : E) (hH : ∀ c < nhs, LoadHolds rd hs c (hsv.getD c 0))
    (hg : 1 + gen ^ n ≠ 0 → P.Rel rd name [1, gen ^ n, Q, hs] []) :
    ∀ j < n, FfIter rd mu nhs hbits hsv Q (gen ^ j) := by
  obtain ⟨fn, hf, hps, hb'⟩ := hl
  rw [ffLoopBody_split] at hb'
  refine loop_guarded (rest := [Q, hs]) hn0 hn rfl
    (loop_sound_flat hf (ffLoopA_flat mu nhs hbits) hb' ?_) hg
  intro σ x hp hA
  rw [hps] at hp
  exact ffLoop_step mu nhs hbits hnhs hb hlen σ x (gen ^ n) Q hs hp hH hA

/-! ## `final_folds` -/

/-- **`final_folds`, soundly**: a call of a specialization whose body is `ffBody loop` and whose
loop is the template establishes `MeaningFinalFolds`. -/
theorem ff_sound {name loop : FnId} {mu nhs hbits : ℕ}
    (hf : FnIsP P name (osParams 3) (ffBody loop))
    (hl : FnIsP P loop (osParams 4) (ffLoopBody mu nhs hbits loop)) (hnhs : 1 ≤ nhs)
    (hb : hbits ≤ mu + 1) {args rets : List E} (hrel : P.Rel rd name args rets) :
    MeaningFinalFolds mu nhs hbits rd args rets := by
  intro n hn0 hn hng hsv hlen hH s hs
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp hrel
  rw [hfind] at hf'
  cases hf'
  rw [hps] at hp
  have ha : ∀ i < 3, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  rw [hbody, ffBody, holdsList_flat_ret _ (by simp [osLoopCallR, Stmt.flat])] at hh
  have hcall := osLoopCallR0_val (by rw [ha 2 (by decide)]; exact hng) hh.1
  obtain ⟨p, lp, lf⟩ := ffLoop_sound hl hnhs hb hlen hn0 hn (args.getD 0 0) (args.getD 1 0) hH
    (fun hne ↦ by
      have h := hcall hne
      rw [List.map_cons, List.map_cons, List.map_nil, Function.comp_apply, Function.comp_apply,
        ha 0 (by decide), ha 1 (by decide)] at h
      exact h) s hs
  rw [loadHolds_mul_gen_pow] at lp lf
  exact ⟨p, by simpa using lp, by rwa [Nat.add_comm] at lf⟩

end
end LeanVM.Guest.Functions.Whir
