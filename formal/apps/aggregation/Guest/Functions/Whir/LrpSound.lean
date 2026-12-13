/-
  Guest.Functions.Whir.LrpSound

  `level_repeats` (a level's queries that sample an opened position again), soundly.
-/

module

import Guest.Functions.Whir.LrSound
public import Guest.Functions.Opening.Marks
import Guest.StmtsAppend
public import Guest.Functions.Whir.Loops
public import Guest.Functions.Whir.DataSpecP
public import Guest.Functions.Whir.HelperT
import Guest.Value.Bits

/-!
# `level_repeats`, soundly

`level_repeats(queries, repeats_g, n_last)` runs one iteration a repeat, `repeats_g = g^R` of them,
at a level of `n` queries, `n_last = g^(n-1)`. Iteration `d` hints `g^r` and `g^o`, checks `r, o < n`
(two range checks, read on a memory image of `2^κ ≥ n` words), stores `1` as query `o`'s mark and
`g^(d+1)` as query `r`'s, and equates their positions and their folds: `RepeatHolds`
(`Opening/Marks.lean`, whose `level_cover` reads the marks).

* `MeaningLevelRepeats n`: on `[queries, g^R, g^(n-1)]`, every repeat `d < R` holds;
* `lrp_sound`: a call of a function whose body and loop are the templates (`lrpBody`,
  `lrpLoopBody`) establishes it.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

variable {P : Program}

/-- **What `level_repeats` establishes** at a level of `n` queries, on `[queries, g^R, g^(n-1)]`:
its `R` repeats. -/
def MeaningLevelRepeats (n : ℕ) (rd : Reader) (args _rets : List E) : Prop :=
  args.getD 2 0 = gen ^ (n - 1) → ∀ R < ordG, args.getD 1 0 = gen ^ R →
    ∀ d < R, RepeatHolds rd (args.getD 0 0) n d

/-! ## The loop -/

theorem lrpLoopBody_split (name : FnId) :
    lrpLoopBody name = (lrpLoopA ++ osLoopTailA 19) ⧺
      [.callIf (.n (19 + 2)) name (.n (19 + 4) :: (List.range (4 - 1)).map fun i ↦ .n (i + 1)),
        .ret []] := by
  simp only [lrpLoopBody, osLoopTail_split, List.append_assoc]

theorem lrpLoopA_flat : (lrpLoopA ++ osLoopTailA 19).all Stmt.flat = true := by
  simp [lrpLoopA, osLoopTailA, Stmt.flat]

/-- **A range check against `g^(n-1)`** on a memory image of `2^κ ≥ n` words: `x = g^e`, `e < n`. -/
theorem rc_lt {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ κ)
    {x y t1 t2 : E} (h1 : LoadHolds L.read x 0 t1) (h2 : gen ^ (n - 1) = x * y)
    (h3 : LoadHolds L.read y 0 t2) : ∃ e < n, x = gen ^ e := by
  obtain ⟨e, he, hx⟩ := (rangeCheck_iff hκ L x hn1 hn).mp
    ⟨y, t1, t2, h1, by rw [← gen_pow_eq_ofK, h2], h3⟩
  exact ⟨e, he, by rw [hx, gen_pow_eq_ofK]⟩

/-- The loop's iteration at `x`: repeat `d` at `x = g^d`. -/
def RepeatAt (rd : Reader) (Q : E) (n : ℕ) (x : E) : Prop :=
  ∀ d, x = gen ^ d → RepeatHolds rd Q n d

/-- **An iteration of the loop at `x`**: at `x = g^d` it is repeat `d`, the loop continuing at
`x·g`. -/
theorem lrpLoop_step {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ 2 ^ κ) {C : CallRel} (σ : Val) (x N Q : E)
    (hp : (osParams 4).map σ = [x, N, gen ^ (n - 1), Q])
    (hA : AllOk C rd σ (lrpLoopA ++ osLoopTailA 19)) :
    RepeatAt rd Q n x ∧ σ (.n (19 + 2)) = x * gen + N ∧
      (.n (19 + 4) :: (List.range (4 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        x * gen :: [N, gen ^ (n - 1), Q] := by
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true, List.cons_append] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [allOk_append] at hA
  obtain ⟨hA, hT⟩ := hA
  obtain ⟨t2, t4⟩ := osLoopTailA_val hT
  refine ⟨fun d hx ↦ ?_, by rw [t2, h0, h1], ?_⟩
  · simp only [lrpLoopA, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_mul, holds_load,
      holds_const, osMul, osLd, osCst] at hA
    obtain ⟨-, ⟨r1, r2, r3⟩, ⟨s1, s2, s3⟩, m12, m13, c14, l14, c15, m16, l16, pa, pb, fa, fb⟩ := hA
    obtain ⟨r, hr, e4⟩ := rc_lt hκ L hn1 hn (hrd ▸ r1) (by rw [← h2]; exact r2) (hrd ▸ r3)
    obtain ⟨o, ho, e5⟩ := rc_lt hκ L hn1 hn (hrd ▸ s1) (by rw [← h2]; exact s2) (hrd ▸ s3)
    have h12 : σ (.n 12) = Q * gen ^ r := by rw [m12, h3, e4]
    have h13 : σ (.n 13) = Q * gen ^ o := by rw [m13, h3, e5]
    have h14 : σ (.n 14) = 1 := by rw [c14, gw_eq (by decide), pow_zero]
    have h16 : σ (.n 16) = gen ^ (d + 1) := by
      rw [m16, c15, h0, hx, gw_eq (by decide), pow_one, ← pow_succ]
    rw [h13, loadHolds_mul_gen_pow] at l14 pa fa
    rw [h12, loadHolds_mul_gen_pow] at l16 pb fb
    rw [h14, Nat.add_comm] at l14
    rw [h16, Nat.add_comm] at l16
    rw [Nat.add_zero] at pa pb
    rw [Nat.add_comm] at fa fb
    exact ⟨r, hr, o, ho, l14, l16, ⟨_, pa, pb⟩, ⟨_, fa, fb⟩⟩
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Nat.zero_add, t4, h0, h1, h2, h3]

/-- **The loop, soundly**: entered from `1` with the bound `g^R`, `0 < R < ord g`, at a level of
`n` queries. -/
theorem lrpLoop_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {name : FnId}
    (hl : FnIsP P name (osParams 4) (lrpLoopBody name)) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ κ)
    {R : ℕ} (hR0 : 0 < R) (hR : R < ordG) (Q : E)
    (hg : 1 + gen ^ R ≠ 0 → P.Rel rd name [1, gen ^ R, gen ^ (n - 1), Q] []) :
    ∀ d < R, RepeatHolds rd Q n d := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  rw [lrpLoopBody_split] at hb
  intro d hd
  refine loop_guarded (B := RepeatAt rd Q n) (rest := [gen ^ (n - 1), Q]) hR0 hR rfl
    (loop_sound_flat hf lrpLoopA_flat hb ?_) hg d hd d rfl
  intro σ x hp hA
  rw [hps] at hp
  exact lrpLoop_step hκ L hrd hn1 hn σ x (gen ^ R) Q hp hA

/-! ## `level_repeats` -/

/-- **`level_repeats`, soundly**: a call of a function whose body is `lrpBody loop` and whose loop
is the template, on a memory image of `2^κ ≥ n` words, establishes `MeaningLevelRepeats n`. -/
theorem lrp_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd = L.read) {name loop : FnId}
    (hf : FnIsP P name (osParams 3) (lrpBody loop))
    (hl : FnIsP P loop (osParams 4) (lrpLoopBody loop)) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ κ)
    {args rets : List E} (hrel : P.Rel rd name args rets) :
    MeaningLevelRepeats n rd args rets := by
  intro hlast R hR hRg d hd
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', σ, hp, hh⟩ := (rel_iff P _ _ _).mp hrel
  rw [hfind] at hf'
  cases hf'
  rw [hps] at hp
  have ha : ∀ i < 3, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  rw [hb, lrpBody, holdsList_flat_ret _ (by simp [osLoopCallR, Stmt.flat])] at hh
  have hcall := osLoopCallR0_val (by rw [ha 1 (by decide)]; exact hRg) hh.1
  refine lrpLoop_sound hκ L hrd hl hn1 hn (by omega) hR (args.getD 0 0) (fun hne ↦ ?_) d hd
  have h := hcall hne
  rw [List.map_cons, List.map_cons, List.map_nil, Function.comp_apply, Function.comp_apply,
    ha 2 (by decide), ha 0 (by decide), hlast] at h
  exact h

end
end LeanVM.Guest.Functions.Whir
