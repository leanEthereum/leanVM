/-
  LeanVM.Guest.B1.Opening.Marks

  A level's marks cover its queries: its paths mark as many queries as it has, each with a mark of
  its own, so every query is one path's.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.B1.Opening.Interface
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Pigeonhole

/-!
# The marks of a level's queries

A level of `n` queries keeps query `s`'s cells at `Q·g^s`: its position at offset `0`, its mark at
`qMark`, its row's fold at `qFold`. `opening_queries` walks `n` paths, path `j` marking the query
`slot j` with `oqMark odd j` (`open_query`), distinct for distinct paths. A cell holds one word, so
two paths mark two queries, and `n` paths mark all `n` of them:

* `oqMark_inj`: the paths' marks are distinct;
* **`marks_cover`**: every query is the slot of exactly one path;
* `meaning_counts`: a call's counts are the ones its words name.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **The paths' marks are distinct**: of `n < ordG` paths after `odd ≤ 1` alone. -/
theorem oqMark_inj {odd n : ℕ} (hodd : odd ≤ 1) (hn : n < ordG) :
    ∀ j < n, ∀ j' < n, oqMark odd j = oqMark odd j' → j = j' := by
  have hn' : n < 2 ^ 64 - 1 := hn
  intro j hj j' hj' h
  unfold oqMark at h
  split_ifs at h with h1 h2 h2
  · omega
  · exact absurd h.symm (gen_pow_ne_zero _)
  · exact absurd h (gen_pow_ne_zero _)
  · have := gen_pow_inj (by omega) (by omega) h
    omega

/-- **The marks cover the queries.** The `n` paths mark their slots, below `n`, with marks `mark j`
distinct for distinct paths. Then the slots are distinct, and every query is one path's. -/
theorem marks_cover {rd : Reader} {Q : E} {n : ℕ} {slot : ℕ → ℕ} {mark : ℕ → E}
    (hm : ∀ j < n, ∀ j' < n, mark j = mark j' → j = j')
    (hs : ∀ j < n, slot j < n ∧ LoadHolds rd Q (qMark + slot j) (mark j)) :
    (∀ j < n, ∀ j' < n, slot j = slot j' → j = j') ∧ ∀ s < n, ∃ j < n, slot j = s := by
  have hinj : ∀ j < n, ∀ j' < n, slot j = slot j' → j = j' := fun j hj j' hj' h ↦ by
    have h2 := (hs j' hj').2
    rw [← h] at h2
    exact hm j hj j' hj' (loadHolds_unique (hs j hj).2 h2)
  exact ⟨hinj, fun s hs' ↦ (cover_of_writeOnce (mem := id) (fun j hj ↦ (hs j hj).1) hinj (fun _ _ ↦ rfl) le_rfl
    s hs').exists⟩

/-- **A call's counts are the ones its words name**: its iterations `N'` (`n_iters_g = g^N'`) and, at level `0`,
its paths before the loop `odd'` (`odd_g = g^odd'`). -/
theorem meaning_counts {sh : OqShape} {cd n N odd : ℕ} {rd : Reader} {ws : List QW}
    {capL flagsL coefs queries tabs nG oddG last zeros : E} {rets : List E} {N' odd' : ℕ}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws [capL, flagsL, coefs, queries, tabs, nG, oddG, last, zeros] rets)
    (hb : sh.base ≤ 1) (hN' : N' < 2 ^ 64 - 1) (ho' : odd' ≤ sh.base) (hn : nG = gen ^ N')
    (ho : sh.base = 1 → oddG = gen ^ odd') : N = N' ∧ odd = odd' := by
  obtain ⟨-, hnG, hNo, hoddG, hoddle, -⟩ := hm
  refine ⟨gen_pow_inj hNo hN' (hnG.symm.trans hn), ?_⟩
  rcases (by omega : sh.base = 0 ∨ sh.base = 1) with h | h
  · omega
  · exact gen_pow_inj (by omega) (by omega) ((hoddG h).symm.trans (ho h))

end
end LeanVM.Guest.B1
