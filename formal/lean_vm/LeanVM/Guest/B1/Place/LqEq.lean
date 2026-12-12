/-
  LeanVM.Guest.B1.Place.LqEq

  `level_queries`' eq table (`eqTreeT`) holds at its honest values on a memory holding the table.
-/

module

public import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD

/-!
# The eq table, honestly

`eqTab alphas n`: the table's words, row `t` (`eqKernel` of the first `t + 1` challenges) from
`2^(t+1) - 2`; on a memory holding it, every row is there (`eqRow_of_reads`). `eqVals alphas n`:
the values `eqTreeT n` defines from value `8`. `eqTree_complete`: at those values, the table at
value `7` and the challenges at value `1`, `eqTreeT n` holds.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-! ## The table -/

/-- The eq table of `n` levels at the challenges `alphas`: row `t`, `eqKernel` of the first
`t + 1`, from `2^(t+1) - 2`. -/
def eqTab (alphas : List E) (n : ℕ) : List E :=
  ((List.range n).map fun t ↦ eqKernel (alphas.take (t + 1))).flatten

theorem eqTab_succ (alphas : List E) (n : ℕ) :
    eqTab alphas (n + 1) = eqTab alphas n ++ eqKernel (alphas.take (n + 1)) := by
  simp [eqTab, List.range_succ]

theorem two_le_two_pow_succ (n : ℕ) : 2 ≤ 2 ^ (n + 1) := by
  rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

theorem eqTab_length {alphas : List E} : ∀ {n : ℕ}, n ≤ alphas.length →
    (eqTab alphas n).length = 2 ^ (n + 1) - 2
  | 0, _ => rfl
  | n + 1, h => by
    rw [eqTab_succ, List.length_append, eqTab_length (by omega), eqKernel_length, List.length_take,
      min_eq_left h]
    have := two_le_two_pow_succ n
    rw [pow_succ 2 (n + 1)]
    omega

theorem eqTab_getD {alphas : List E} : ∀ {n : ℕ}, n ≤ alphas.length → ∀ t < n, ∀ i < 2 ^ (t + 1),
    (eqTab alphas n).getD (2 ^ (t + 1) - 2 + i) 0 = (eqKernel (alphas.take (t + 1))).getD i 0
  | 0, _, t, ht, _, _ => absurd ht (Nat.not_lt_zero _)
  | n + 1, hn, t, ht, i, hi => by
    rw [eqTab_succ]
    have hl := eqTab_length (alphas := alphas) (n := n) (by omega)
    have h2 := two_le_two_pow_succ t
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · have hp : 2 ^ (t + 1 + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ 2 (t + 1)] at hp
      rw [List.getD_append _ _ _ _ (by rw [hl]; omega), eqTab_getD (by omega) t ht i hi]
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

/-- **A memory holding the table holds its rows.** -/
theorem eqRow_of_reads {alphas : List E} {n t : ℕ} {T : E} (hn : n ≤ alphas.length)
    (h : ReadsAt rd T (eqTab alphas n)) (ht : t < n) : EqRow rd T alphas t := fun i hi ↦ by
  have hl := eqTab_length hn
  have hp : 2 ^ (t + 1 + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ 2 (t + 1)] at hp
  have h2 := two_le_two_pow_succ t
  have hk : 2 ^ (t + 1) - 2 + i < (eqTab alphas n).length := by rw [hl]; omega
  have := h _ hk
  rwa [List.getElem_eq_getD 0, eqTab_getD hn t ht i hi] at this

/-! ## The values -/

/-- Blocks of three, by index: block `i`'s cell `c` at `3·i + c`. -/
theorem getD_flatten_range3 (F : ℕ → List E) (hF : ∀ i, (F i).length = 3) :
    ∀ m, ((List.range m).map F).flatten.length = 3 * m ∧
      ∀ i < m, ∀ c < 3, ((List.range m).map F).flatten.getD (3 * i + c) 0 = (F i).getD c 0
  | 0 => ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨hl, hg⟩ := getD_flatten_range3 F hF m
    rw [List.range_succ, List.map_append, List.flatten_append]
    refine ⟨by simp [hl, hF]; omega, fun i hi c hc ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hl]; omega), hg i hi c hc]
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
      simp

/-- The values `eqLevel t` defines: `α_t`, `1`, `1 + α_t`, then per entry `pw` of row `t - 1` the
entry and its two products. -/
def eqLevelVals (alphas : List E) (t : ℕ) : List E :=
  [alphas.getD t 0, 1, 1 + alphas.getD t 0] ++
    ((List.range (2 ^ t)).map fun i ↦
      [(eqKernel (alphas.take t)).getD i 0, (eqKernel (alphas.take t)).getD i 0 * (1 + alphas.getD t 0),
        (eqKernel (alphas.take t)).getD i 0 * alphas.getD t 0]).flatten

theorem eqLevelVals_length (alphas : List E) (t : ℕ) : (eqLevelVals alphas t).length = eqLevelLen t := by
  rw [eqLevelVals, List.length_append, (getD_flatten_range3 _ (fun _ ↦ rfl) _).1, eqLevelLen]
  rfl

/-- The values `eqLevels t f` defines. -/
def eqLevelsVals (alphas : List E) : ℕ → ℕ → List E
  | _, 0 => []
  | t, f + 1 => eqLevelVals alphas t ++ eqLevelsVals alphas (t + 1) f

theorem eqLevelsEnd_eq (alphas : List E) : ∀ (t f k : ℕ),
    eqLevelsEnd t f k = k + (eqLevelsVals alphas t f).length
  | _, 0, k => rfl
  | t, f + 1, k => by
    rw [eqLevelsEnd, eqLevelsVals, List.length_append, eqLevelVals_length, eqLevelsEnd_eq alphas (t + 1) f]
    omega

/-- The values `eqTreeT n` defines from value `8`: level `0`'s (`α_0`, `1`, `1 + α_0`), then the
levels `1 .. n - 1`. -/
def eqVals (alphas : List E) (n : ℕ) : List E :=
  [alphas.getD 0 0, 1, 1 + alphas.getD 0 0] ++ eqLevelsVals alphas 1 (n - 1)

theorem eqEnd_eq (alphas : List E) (n : ℕ) : eqEnd n = 8 + (eqVals alphas n).length := by
  rw [eqEnd, eqLevelsEnd_eq alphas, eqVals, List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

/-! ## The levels -/

private theorem getD_map_mulC (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **One level of the eq table, honestly**: at its values, rows `t - 1` and `t` at the table. -/
theorem eqLevel_complete {C : CallRel} {σ : Val} {alphas : List E} {t k : ℕ} (ht1 : 1 ≤ t)
    (ht : t < alphas.length) (hal : ReadsAt rd (σ (.n 1)) alphas)
    (hv : ∀ i < eqLevelLen t, σ (.n (k + i)) = (eqLevelVals alphas t).getD i 0)
    (hprev : EqRow rd (σ (.n 7)) alphas (t - 1)) (hrow : EqRow rd (σ (.n 7)) alphas t) :
    AllOk C rd σ (eqLevel t k) := by
  have hE : eqLevelLen t = 3 + 3 * 2 ^ t := rfl
  have ha : alphas.getD t 0 = alphas[t] := List.getD_eq_getElem _ _ ht
  have v0 := hv 0 (by rw [hE]; omega)
  have v1 := hv 1 (by rw [hE]; omega)
  have v2 := hv 2 (by rw [hE]; omega)
  simp only [eqLevelVals, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2
  have hlen : (eqKernel (alphas.take t)).length = 2 ^ t := by
    rw [eqKernel_length, List.length_take, min_eq_left (by omega)]
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  have hker := eqKernel_take_succ ht
  unfold eqLevel
  rw [allOk_append, allOk_flatten]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd, osCst,
      osAdd]
    refine ⟨?_, by rw [v1, word_one], by rw [v2, v1, v0]⟩
    rw [v0, ha]
    exact hal _ ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  rw [List.mem_range] at hi
  set pw := (eqKernel (alphas.take (t' + 1))).getD i 0 with hpw
  have hw : ∀ c < 3, σ (.n (k + 3 + 3 * i + c)) =
      [pw, pw * (1 + alphas.getD (t' + 1) 0), pw * alphas.getD (t' + 1) 0].getD c 0 := fun c hc ↦ by
    rw [show k + 3 + 3 * i + c = k + (3 + (3 * i + c)) by omega, hv _ (by rw [hE]; omega), eqLevelVals,
      List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rw [(getD_flatten_range3 _ (fun _ ↦ rfl) _).2 i hi c hc]
  have w0 := hw 0 (by omega)
  have w1 := hw 1 (by omega)
  have w2 := hw 2 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at w0 w1 w2
  rw [ha] at w1 w2 v0 v2
  have hi2 : i < 2 ^ (t' + 1 + 1) := by rw [pow_succ 2 (t' + 1)]; omega
  have hi3 : 2 ^ (t' + 1) + i < 2 ^ (t' + 1 + 1) := by rw [pow_succ 2 (t' + 1)]; omega
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, osLd, osMul]
  refine ⟨?_, by rw [w1, w0, v2], ?_, by rw [w2, w0, v0], ?_⟩
  · rw [w0]; exact hprev i hi
  · have := hrow i hi2
    rw [hker, List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact hi), getD_map_mulC] at this
    rw [w1]; exact this
  · have := hrow (2 ^ (t' + 1) + i) hi3
    rw [hker, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega), List.length_map, hlen,
      Nat.add_sub_cancel_left, getD_map_mulC, ← Nat.add_assoc] at this
    rw [w2]; exact this

/-- **Levels `t .. t + f - 1` of the eq table, honestly.** -/
theorem eqLevels_complete {C : CallRel} {σ : Val} {alphas : List E} (hal : ReadsAt rd (σ (.n 1)) alphas) :
    ∀ (f t k : ℕ), 1 ≤ t → t + f ≤ alphas.length →
      (∀ i < (eqLevelsVals alphas t f).length, σ (.n (k + i)) = (eqLevelsVals alphas t f).getD i 0) →
      (∀ s, t - 1 ≤ s → s < t + f → EqRow rd (σ (.n 7)) alphas s) → AllOk C rd σ (eqLevels t f k)
  | 0, _, _, _, _, _, _ => fun _ h ↦ by simp [eqLevels] at h
  | f + 1, t, k, ht1, htf, hv, hr => by
    have hl := eqLevelVals_length alphas t
    rw [eqLevels, allOk_append]
    refine ⟨eqLevel_complete ht1 (by omega) hal (fun i hi ↦ ?_) (hr _ le_rfl (by omega))
      (hr _ (by omega) (by omega)), eqLevels_complete hal f (t + 1) _ (by omega) (by omega)
      (fun i hi ↦ ?_) fun s hs1 hs2 ↦ hr s (by omega) (by omega)⟩
    · have := hv i (by rw [eqLevelsVals, List.length_append]; omega)
      rwa [eqLevelsVals, List.getD_append _ _ _ _ (by omega)] at this
    · have := hv (eqLevelLen t + i) (by rw [eqLevelsVals, List.length_append]; omega)
      rwa [eqLevelsVals, List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left,
        ← Nat.add_assoc] at this

/-- **`eqtree`, honestly**: at its values from value `8`, the challenges at value `1` and the table
at value `7`, `eqTreeT n` holds. -/
theorem eqTree_complete {C : CallRel} {σ : Val} {n : ℕ} (hn : 1 ≤ n) {alphas : List E}
    (hl : n ≤ alphas.length) (hal : ReadsAt rd (σ (.n 1)) alphas) (h6 : σ (.n 6) = gw (2 ^ (n + 1) - 2))
    (hv : ∀ i < (eqVals alphas n).length, σ (.n (8 + i)) = (eqVals alphas n).getD i 0)
    (htab : ReadsAt rd (σ (.n 7)) (eqTab alphas n)) : AllOk C rd σ (eqTreeT n) := by
  have hr : ∀ s < n, EqRow rd (σ (.n 7)) alphas s := fun s hs ↦ eqRow_of_reads hl htab hs
  have v0 := hv 0 (by simp [eqVals])
  have v1 := hv 1 (by simp [eqVals])
  have v2 := hv 2 (by simp [eqVals])
  simp only [eqVals, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at v0 v1 v2
  have ha : alphas.getD 0 0 = alphas[0] := List.getD_eq_getElem _ _ (by omega)
  have r0 := hr 0 hn
  unfold eqTreeT
  rw [allOk_append, allOk_append]
  refine ⟨?_, ?_, eqLevels_complete hal (n - 1) 1 11 le_rfl (by omega) (fun i hi ↦ ?_)
    fun s _ hs ↦ hr s (by omega)⟩
  · simp only [osHeap, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, osCst, h6]
    trivial
  · simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd, osCst,
      osAdd]
    have e0 := r0 0 (by decide)
    have e1 := r0 1 (by decide)
    rw [eqKernel_take_succ (t := 0) (by omega)] at e0 e1
    simp [eqKernel] at e0 e1
    refine ⟨by rw [v0, ha]; exact hal 0 (by omega), by rw [v1, word_one], by rw [v2, v1, v0], ?_, ?_⟩
    · rw [v2, ha]; exact e0
    · rw [v0, ha]; exact e1
  · have := hv (3 + i) (by simp [eqVals]; omega)
    rw [eqVals, List.getD_append_right _ _ _ _ (by simp), show 8 + (3 + i) = 11 + i by omega] at this
    simpa using this

end
end LeanVM.Guest.B1.Whir
