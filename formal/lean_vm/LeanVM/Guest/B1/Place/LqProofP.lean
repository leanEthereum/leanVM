/-
  LeanVM.Guest.B1.Place.LqProofP

  `level_queries` complete placed at every specialization, with its pops: the cap's and the flags' words, the distinct positions' count, its opened positions' entries and its repeats'.
-/

module

public import LeanVM.Guest.B1.Place.LqProof
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Place.LqWords
import LeanVM.Guest.B1.Opening.CapPlacedE
public import LeanVM.Guest.B1.Opening.LeafPops
import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.Memory.NoWitness
import LeanVM.Guest.B1.Place.LpProof
public import LeanVM.Guest.B1.Place.HelperAtPE
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Whir.HelperAll
public import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import LeanVM.Protocol.Verifier.EqKernel

/-!
# `level_queries`, placed with its pops

`LqProof`'s walk with `kidsFromInPE_of_kidsEPE` and `relAtInPE_of_walk`: the eq table is `level_queries`' own buffer, `verify_merkle_cap` pops nothing (`mc_noWit`), `opening_queries` its opened positions' entries (`OqCompleteDEP`), `level_repeats` its repeats' (`level_repeats_completeAtEP`), the final level's `final_folds` nothing, and the body the cap's and the flags' heap words and the hinted count (`lq_splice`, `words_heap_of_reads`).

* `eqTabW`, `eqTreeA_complete`: the eq table's honest words, and its statements holding at their values (`eqVals`);
* `lqHV`, `lq_vals`: the head's and the calls' honest values, where the walk reads them;
* `OqCompleteDEPE`: `OqCompleteDEP` by a tree every node of which satisfies a node predicate `Qn`
  (`OqCompleteDEP.toDEPE`: at the true one);
* `LqAtEP`: `level_queries` at an entry of `lqTable`, placed, popping `lqPopsE`, by a tree of exactly `lqN` words;
  `LqAtEPE`: by a tree every node of which satisfies a node predicate `Qn`;
* `lq_placedEPE`: one specialization, from its callees' placed statements, `Qn` at its node and at every valid tree
  of `verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-! ## The eq table, honestly -/

/-- The eq table's honest words: its rows `t < n`, `eqKernel` of the first `t + 1` challenges. -/
def eqTabW (al : List E) (n : ℕ) : List E := (List.range n).flatMap fun t ↦ eqKernel (al.take (t + 1))

theorem eqTabW_length {al : List E} : ∀ {n : ℕ}, n ≤ al.length → (eqTabW al n).length = 2 ^ (n + 1) - 2
  | 0, _ => rfl
  | n + 1, h => by
    have ih := eqTabW_length (al := al) (n := n) (by omega)
    have h2 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    simp only [eqTabW, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at ih ⊢
    rw [ih, eqKernel_length, List.length_take, min_eq_left h, pow_succ 2 (n + 1)]
    omega

/-- **Row `t` of the honest table**, from `2^(t+1) - 2`. -/
theorem eqTabW_getD {al : List E} {n t i : ℕ} (hn : n ≤ al.length) (ht : t < n) (hi : i < 2 ^ (t + 1)) :
    (eqTabW al n).getD (2 ^ (t + 1) - 2 + i) 0 = (eqKernel (al.take (t + 1))).getD i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := eqTabW_length (al := al) (n := n) (by omega)
    simp only [eqTabW, List.range_succ, List.flatMap_append, List.flatMap_singleton] at ih hl ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · have h2 : 2 ^ (t + 1 + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [List.getD_append _ _ _ _ (by rw [hl, pow_succ 2 (t + 1)] at *; omega), ih (by omega) ht]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]

/-- The honest table holds every row. -/
theorem eqRow_of_tab {rd : Reader} {TAB : E} {al : List E} {n : ℕ} (hn : n ≤ al.length)
    (h : ReadsAt rd TAB (eqTabW al n)) {t : ℕ} (ht : t < n) : EqRow rd TAB al t := by
  intro i hi
  have hl := eqTabW_length (al := al) (n := n) hn
  have h2 : 2 ^ (t + 1 + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← eqTabW_getD hn ht hi]
  exact readsAt_getD' h (by rw [hl, pow_succ 2 (t + 1)] at *; omega)

/-- The values `eqLevel t` takes, at the honest challenges `al`. -/
def eqLvVals (al : List E) (t : ℕ) : List E :=
  [al.getD t 0, word 1 0, word 1 0 + al.getD t 0] ++ (List.range (2 ^ t)).flatMap fun i ↦
    [(eqKernel (al.take t)).getD i 0, (eqKernel (al.take t)).getD i 0 * (word 1 0 + al.getD t 0),
      (eqKernel (al.take t)).getD i 0 * al.getD t 0]

theorem getD_flatMap_three (f : ℕ → List E) (hf : ∀ i, (f i).length = 3) :
    ∀ (n i m : ℕ), i < n → m < 3 → ((List.range n).flatMap f).getD (3 * i + m) 0 = (f i).getD m 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, m, hi, hm => by
    have hl : ((List.range n).flatMap f).length = 3 * n := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.range_succ, List.flatMap_append, hf]; ring
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by omega), getD_flatMap_three f hf n i m hi hm]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, show 3 * i + m - 3 * i = m by omega]

/-- **One level of the eq table, honestly**: at its values, the challenges at value `1` and rows `t - 1`
and `t` at the table (value `7`). -/
theorem eqLevel_complete {C : CallRel} {rd : Reader} {σ : Val} {al : List E} {t k : ℕ} (ht1 : 1 ≤ t)
    (ht : t < al.length) (hal : ReadsAt rd (σ (.n 1)) al) (hprev : EqRow rd (σ (.n 7)) al (t - 1))
    (hcur : EqRow rd (σ (.n 7)) al t) (hv : ∀ j < eqLevelLen t, σ (.n (k + j)) = (eqLvVals al t).getD j 0) :
    AllOk C rd σ (eqLevel t k) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  have hα : al.getD (t + 1) 0 = al[t + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  have hlen : (eqKernel (al.take (t + 1))).length = 2 ^ (t + 1) := by
    rw [eqKernel_length, List.length_take, min_eq_left (by omega)]
  have h3 : ∀ i, ([(eqKernel (al.take (t + 1))).getD i 0,
      (eqKernel (al.take (t + 1))).getD i 0 * (word 1 0 + al.getD (t + 1) 0),
      (eqKernel (al.take (t + 1))).getD i 0 * al.getD (t + 1) 0] : List E).length = 3 := fun _ ↦ rfl
  have hw : ∀ i < 2 ^ (t + 1), ∀ m < 3, σ (.n (k + 3 + 3 * i + m)) =
      ([(eqKernel (al.take (t + 1))).getD i 0,
        (eqKernel (al.take (t + 1))).getD i 0 * (word 1 0 + al.getD (t + 1) 0),
        (eqKernel (al.take (t + 1))).getD i 0 * al.getD (t + 1) 0] : List E).getD m 0 := fun i hi m hm ↦ by
    have hlt : 3 + 3 * i + m < eqLevelLen (t + 1) := by unfold eqLevelLen; omega
    rw [show k + 3 + 3 * i + m = k + (3 + (3 * i + m)) by ring, hv _ (by unfold eqLevelLen at hlt ⊢; omega),
      eqLvVals, List.getD_append_right _ _ _ _ (by simp), show (3 + (3 * i + m)) - [al.getD (t + 1) 0, word 1 0,
        word 1 0 + al.getD (t + 1) 0].length = 3 * i + m by simp,
      getD_flatMap_three _ h3 _ i m hi hm]
  have v0 : σ (.n k) = al[t + 1] := by
    have := hv 0 (by unfold eqLevelLen; omega); rw [Nat.add_zero] at this; rw [this, ← hα]; rfl
  have v1 : σ (.n (k + 1)) = word 1 0 := hv 1 (by unfold eqLevelLen; omega)
  have v2 : σ (.n (k + 2)) = word 1 0 + al[t + 1] := by rw [hv 2 (by unfold eqLevelLen; omega), ← hα]; rfl
  unfold eqLevel
  rw [allOk_append, allOk_flatten]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd,
      osCst, osAdd]
    rw [v0, v1, v2]
    exact ⟨hal (t + 1) ht, rfl, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  rw [List.mem_range] at hi
  have w0 := hw i hi 0 (by omega)
  have w1 := hw i hi 1 (by omega)
  have w2 := hw i hi 2 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at w0 w1 w2
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, osLd, osMul]
  have hci := hcur i (by rw [pow_succ 2 (t + 1)]; omega)
  have hci' := hcur (2 ^ (t + 1) + i) (by rw [pow_succ 2 (t + 1)]; omega)
  rw [eqKernel_take_succ ht, List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact hi),
    List.getD_eq_getElem?_getD, List.getElem?_map] at hci
  rw [eqKernel_take_succ ht, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega),
    List.length_map, hlen, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map] at hci'
  have hk : ∀ c : E, (Option.map (· * c) (eqKernel (al.take (t + 1)))[i]?).getD 0 =
      (eqKernel (al.take (t + 1))).getD i 0 * c := fun c ↦ by
    rw [List.getD_eq_getElem?_getD]; cases (eqKernel (al.take (t + 1)))[i]? <;> simp
  rw [hk] at hci hci'
  refine ⟨by rw [w0]; exact hprev i hi, by rw [w1, w0, v2, hα], ?_, by rw [w2, w0, v0, hα], ?_⟩
  · rw [w1, word_one, hα]; exact hci
  · rw [w2, hα, show 2 ^ (t + 1 + 1) - 2 + (2 ^ (t + 1) + i) = 2 ^ (t + 1 + 1) - 2 + 2 ^ (t + 1) + i by omega]
      at *
    exact hci'

theorem eqLvVals_length (al : List E) (t : ℕ) : (eqLvVals al t).length = eqLevelLen t := by
  have : ∀ n, ((List.range n).flatMap fun i ↦ [(eqKernel (al.take t)).getD i 0,
      (eqKernel (al.take t)).getD i 0 * (word 1 0 + al.getD t 0),
      (eqKernel (al.take t)).getD i 0 * al.getD t 0]).length = 3 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        List.length_cons, List.length_nil]; ring
  simp only [eqLvVals, List.length_append, this, eqLevelLen, List.length_cons, List.length_nil]

/-- The values `eqLevels t f` takes. -/
def eqLvsVals (al : List E) : ℕ → ℕ → List E
  | _, 0 => []
  | t, f + 1 => eqLvVals al t ++ eqLvsVals al (t + 1) f

theorem eqLvsVals_length (al : List E) : ∀ (t f k : ℕ), k + (eqLvsVals al t f).length = eqLevelsEnd t f k
  | _, 0, _ => rfl
  | t, f + 1, k => by
    rw [eqLvsVals, eqLevelsEnd, List.length_append, eqLvVals_length, ← eqLvsVals_length al (t + 1) f]
    ring

/-- **Levels `t .. t + f - 1` of the eq table, honestly.** -/
theorem eqLevels_complete {C : CallRel} {rd : Reader} {σ : Val} {al : List E}
    (hal : ReadsAt rd (σ (.n 1)) al) (htab : ∀ s < al.length, EqRow rd (σ (.n 7)) al s) :
    ∀ (f t k : ℕ), 1 ≤ t → t + f ≤ al.length →
      (∀ j < (eqLvsVals al t f).length, σ (.n (k + j)) = (eqLvsVals al t f).getD j 0) →
      AllOk C rd σ (eqLevels t f k)
  | 0, _, _, _, _, _ => allOk_nil
  | f + 1, t, k, ht1, htf, hv => by
    have hl := eqLvVals_length al t
    rw [eqLevels, allOk_append]
    refine ⟨eqLevel_complete ht1 (by omega) hal (htab _ (by omega)) (htab _ (by omega)) fun j hj ↦ ?_,
      eqLevels_complete hal htab f (t + 1) _ (by omega) (by omega) fun j hj ↦ ?_⟩
    · rw [hv j (by rw [eqLvsVals, List.length_append]; omega), eqLvsVals,
        List.getD_append _ _ _ _ (by omega)]
    · rw [Nat.add_assoc, hv _ (by rw [eqLvsVals, List.length_append]; omega), eqLvsVals,
        List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]

/-- The values the eq table's statements take, from value `8`. -/
def eqVals (al : List E) (n : ℕ) : List E :=
  [al.getD 0 0, word 1 0, word 1 0 + al.getD 0 0] ++ eqLvsVals al 1 (n - 1)

theorem eqVals_length (al : List E) (n : ℕ) : 8 + (eqVals al n).length = eqEnd n := by
  have := eqLvsVals_length al 1 (n - 1) 11
  rw [eqVals, List.length_append, eqEnd, ← this]
  simp only [List.length_cons, List.length_nil]
  ring

/-- **The eq table's statements, honestly**: at their values from `8`, the `n ≥ 1` challenges at value `1`
and the honest table at value `7`. -/
theorem eqTreeA_complete {C : CallRel} {rd : Reader} {σ : Val} {al : List E} {n : ℕ} (hn : 1 ≤ n)
    (hl : al.length = n) (hal : ReadsAt rd (σ (.n 1)) al) (htab : ReadsAt rd (σ (.n 7)) (eqTabW al n))
    (hv : ∀ j < (eqVals al n).length, σ (.n (8 + j)) = (eqVals al n).getD j 0) :
    AllOk C rd σ (eqTreeA n) := by
  have hrow : ∀ s < al.length, EqRow rd (σ (.n 7)) al s := fun s hs ↦ eqRow_of_tab hl.ge htab (by omega)
  have hα : al.getD 0 0 = al[0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have v8 : σ (.n 8) = al[0] := by rw [hv 0 (by simp [eqVals]), ← hα]; rfl
  have v9 : σ (.n 9) = word 1 0 := hv 1 (by simp [eqVals])
  have v10 : σ (.n 10) = word 1 0 + al[0] := by rw [hv 2 (by simp [eqVals]), ← hα]; rfl
  have hk : al.take 1 = [al[0]] := by
    rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem (by omega)]; rfl
  have r0 := hrow 0 (by omega) 0 (by decide)
  have r1 := hrow 0 (by omega) 1 (by decide)
  rw [hk] at r0 r1
  simp only [eqKernel, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, one_mul,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
  rw [eqTreeA, allOk_append]
  refine ⟨?_, eqLevels_complete hal hrow (n - 1) 1 11 le_rfl (by omega) fun j hj ↦ ?_⟩
  · simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd,
      osCst, osAdd]
    rw [v8, v9, v10, word_one]
    exact ⟨hal 0 (by omega), rfl, rfl, r0, r1⟩
  · have hlen : (eqVals al n).length = 3 + (eqLvsVals al 1 (n - 1)).length := by
      simp only [eqVals, List.length_append, List.length_cons, List.length_nil]
    rw [show 11 + j = 8 + (3 + j) by ring, hv _ (by omega), eqVals, List.getD_append_right _ _ _ _ (by simp)]
    simp

/-! ## The body's parts and its honest values -/

/-- `level_queries`' calls after its head (`lqBodyR`): `opening_queries`, `g^q / g^D` repeats, `level_repeats`,
at the final level `final_folds`. -/
def lqCallsB (q base folds leaf d cd mu fin : ℕ) : List Stmt :=
  [.call (oqName base folds leaf (d - cd))
      [.n (lqCapL q base folds cd), .n (lqFlagsL q base folds cd), .n (lqEqw q base folds cd), .n 3, .n 5,
        .n (lqItersG (eqEnd folds)), .n (lqOddG q base folds cd), .n (lqLast q base folds cd), .n 4] [],
    osCst (lqE q base folds cd) (gw q),
    osMul (lqE q base folds cd) (lqE q base folds cd + 1) (lqDistinct q base folds cd),
    osCst (lqE q base folds cd + 2) (gw (q - 1)),
    .call levelRepeatsName [.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)] []] ++
  (if fin = 1 then [osCst (lqE q base folds cd + 3) (gw q),
    .call (finalFoldsName mu) [.n 3, .n 2, .n (lqE q base folds cd + 3)] []] else [])

/-- The root copied to `level_queries`' first returned values. -/
def lqCpB (q base folds cd fin : ℕ) : List Stmt :=
  [osCp (lqE q base folds cd + 3 + fin) (lqRoot base (eqEnd folds)),
    osCp (lqE q base folds cd + 3 + fin + 1) (lqRoot base (eqEnd folds) + 1)]

/-- `λ^q` by square and multiply, copied to the last returned value. -/
def lqPwB (q base folds cd fin : ℕ) : List Stmt :=
  (osPowSteps 0 (osPowDigits q) 0 (lqE q base folds cd + 3 + fin + 2)).1 ++
    [osCp (lqE q base folds cd + 3 + fin + 2 + osPowLen q)
      (osPowSteps 0 (osPowDigits q) 0 (lqE q base folds cd + 3 + fin + 2)).2]

theorem lqPreB_split (q base folds leaf d cd mu fin : ℕ) :
    lqPreB q base folds leaf d cd mu fin = eqTreeT folds ++ (lqHead q base folds cd (eqEnd folds)).1 ++
      lqCallsB q base folds leaf d cd mu fin ++ lqCpB q base folds cd fin ++ lqPwB q base folds cd fin := by
  simp only [lqPreB, lqBodyR, lqCallsB, lqCpB, lqPwB, List.append_assoc]

/-- The honest values of `level_queries`' head and calls, from the first value past the eq table: the
buffers' sizes and pointers, the hinted counts `g^N` (and `g^odd` at level 0), the range check's words
`rc`, the root, the cap's leaves' and their flags' pointers, the eq table's last row, the repeats' count
`g^R`, the root again. -/
noncomputable def lqHV (base fin folds cd q N odd R : ℕ) (rc : E × E × E) (TAB CAP FL r0 r1 : E) : List E :=
  [gw (4 * 2 ^ cd), CAP, gw (2 ^ (cd + 1)), FL, gen ^ N] ++
    (if base = 1 then [gen ^ odd, gen ^ N * gen ^ N, gen ^ N * gen ^ N * gen ^ odd] else []) ++
    [gw (ligPosCap - 1), rc.1, rc.2.1, rc.2.2, r0, r1, gw (2 ^ (cd + 1)), CAP * gw (2 ^ (cd + 1)),
      gw (2 ^ cd), FL * gw (2 ^ cd)] ++
    (if 2 ^ folds - 2 = 0 then [] else [gw (2 ^ folds - 2), TAB * gw (2 ^ folds - 2)]) ++
    (if base = 1 then [] else [gw 0]) ++ [gw (q - 1), gw q, gen ^ R, gw (q - 1)] ++
    (if fin = 1 then [gw q] else []) ++ [r0, r1]

/-- The distinct positions' count's entry, as the head hints it. -/
def lqCountE (σ : Val) (base o : ℕ) : List Pop :=
  [("merkle_distinct", if base = 1 then [σ (.n (o + 4)), σ (.n (o + 5))] else [σ (.n (o + 4))])]

theorem gw_zero_one : gw 0 = 1 := by rw [Whir.gw_eq (by decide : (0 : ℕ) < u128Bound), pow_zero]

/-- **The head and the calls hold at the honest values**, and read them where the walk does. -/
theorem lq_vals {q base folds leaf d cd mu fin N odd R : ℕ} (hb : base ≤ 1) (hf : fin ≤ 1) {rd : Reader}
    {σ : Val} {hP qP zeros tP TAB CAP FL r0 r1 : E} {rc : E × E × E}
    (p2 : σ (.n 2) = hP) (p3 : σ (.n 3) = qP) (p4 : σ (.n 4) = zeros) (p5 : σ (.n 5) = tP)
    (h7 : σ (.n 7) = TAB)
    (hH : (List.range (lqHV base fin folds cd q N odd R rc TAB CAP FL r0 r1).length).map
      (fun c ↦ σ (.n (eqEnd folds + c))) = lqHV base fin folds cd q N odd R rc TAB CAP FL r0 r1)
    (c1 : LoadHolds rd (gen ^ N) 0 rc.2.1) (c2 : gw (ligPosCap - 1) = gen ^ N * rc.1)
    (c3 : LoadHolds rd rc.1 0 rc.2.2)
    (hdiv : gw q = gen ^ R * (if base = 1 then gen ^ N * gen ^ N * gen ^ odd else gen ^ N)) :
    AllOk (fun _ _ _ ↦ True) rd σ ((lqHead q base folds cd (eqEnd folds)).1 ++
      lqCallsB q base folds leaf d cd mu fin ++ lqCpB q base folds cd fin) ∧
    σ (.n (eqEnd folds)) = gw (4 * 2 ^ cd) ∧ σ (.n (lqCap (eqEnd folds))) = CAP ∧
    σ (.n (eqEnd folds + 2)) = gw (2 ^ (cd + 1)) ∧ σ (.n (lqFlags (eqEnd folds))) = FL ∧
    [V.n (lqRoot base (eqEnd folds)), .n (lqRoot base (eqEnd folds) + 1)].map σ = [r0, r1] ∧
    (lqOqArgsV q base folds cd).map σ = [CAP * gw (2 ^ (cd + 1)), FL * gw (2 ^ cd), TAB * gw (2 ^ folds - 2),
      qP, tP, gen ^ N, if base = 1 then gen ^ odd else gw 0, gw (q - 1), zeros] ∧
    [V.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)].map σ = [qP, gen ^ R, gw (q - 1)] ∧
    (fin = 1 → [V.n 3, .n 2, .n (lqE q base folds cd + 3)].map σ = [qP, hP, gw q]) ∧
    [V.n (lqE q base folds cd + 3 + fin), .n (lqE q base folds cd + 3 + fin + 1)].map σ = [r0, r1] ∧
    lqCountE σ base (eqEnd folds) = [("merkle_distinct", if base = 1 then [gen ^ N, gen ^ odd] else [gen ^ N])] := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl <;>
    by_cases hw : 2 ^ folds - 2 = 0 <;>
    simp [lqHV, hw, List.range_succ] at hH <;>
    simp [lqHead, lqCallsB, lqCpB, lqRoot, lqHeadLen, eqwT, hw, lqOqArgsV, lqE, lqCountE, lqCapL, lqFlagsL,
      lqEqw, lqOddG, lqLast, lqDistinct, hH, p2, p3, p4, p5, h7, allOk_cons, allOk_nil, Whir.StmtOk, Atom.Holds,
      osCst, osCp, osMul, osHeap, gw_zero_one, c1, c3] <;>
    exact ⟨by simpa using c2, by simpa using hdiv⟩

theorem lqHV_length {base fin : ℕ} (hb : base ≤ 1) (hf : fin ≤ 1) (folds cd q N odd R : ℕ) (rc : E × E × E)
    (TAB CAP FL r0 r1 : E) :
    eqEnd folds + (lqHV base fin folds cd q N odd R rc TAB CAP FL r0 r1).length =
      lqE q base folds cd + 3 + fin + 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl <;>
    by_cases hw : 2 ^ folds - 2 = 0 <;>
    simp [lqHV, hw, lqE, lqHead, lqRoot, lqHeadLen, eqwT]

/-! ## The body's entries -/

section
variable {rd : Reader} {σ : Val}

theorem osPowSteps_noWit (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ), noWit (osPowSteps x ds acc k).1 = true
  | [], _, _ => rfl
  | d :: ds, acc, k => by
    unfold osPowSteps
    split
    · show noWit ([osMul k acc acc, osMul (k + 1) k x] ++ _) = true
      rw [noWit_append, osPowSteps_noWit x ds]; rfl
    · show noWit ([osMul k acc acc] ++ _) = true
      rw [noWit_append, osPowSteps_noWit x ds]; rfl

theorem eqTreeT_noWit {n : ℕ} (hn : 1 ≤ n) : noWit (eqTreeT n) = true := by
  rw [eqTreeT_eq, noWit_append]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, noWit_iff.mpr fun s hs ↦ ?_⟩
  rcases eqTree_stmts hn s hs with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;> rfl

theorem eqwT_noWit (n k : ℕ) : noWit (eqwT n k).1 = true := by unfold eqwT; split <;> rfl

/-- **A heap hint's words are the memory's** at its pointer. -/
theorem words_heap_of_reads {p : V} {P : E} {ws : List E} (hp : σ p = P)
    (hr : ReadsAt rd P ws) : Dest.words rd σ (.heap p 0 ws.length) = ws :=
  List.ext_getElem (by simp [Dest.words]) fun k _ h2 => by simp [Dest.words, hp, (hr k h2).2]

/-- The cap's and the flags' entries: `4·2^cd` cells at the cap's pointer, `2·2^cd` at the flags'. -/
def capPops (rd : Reader) (σ : Val) (cd o : ℕ) : List Pop :=
  [("merkle_caps", Dest.words rd σ (.heap (.n (lqCap o)) 0 (4 * 2 ^ cd))),
    ("merkle_cap_active", Dest.words rd σ (.heap (.n (lqFlags o)) 0 (2 ^ (cd + 1))))]

/-- `level_queries`' head pops the cap, its flags and the count, then its cap check's entries. -/
theorem lqHead_splice (q base folds cd o : ℕ) (kc : List Pop) :
    SplicePops rd σ (lqHead q base folds cd o).1 [kc] (capPops rd σ cd o ++ lqCountE σ base o ++ kc) := by
  have h0 : SplicePops rd σ (osHeap (4 * 2 ^ cd) o ++
      [.atom (.hint (.witness "merkle_caps" (.heap (.n (lqCap o)) 0 (4 * 2 ^ cd))))] ++
      osHeap (2 ^ (cd + 1)) (o + 2) ++
      [.atom (.hint (.witness "merkle_cap_active" (.heap (.n (lqFlags o)) 0 (2 ^ (cd + 1)))))]) ([] ++ [] ++ [] ++ [])
      (capPops rd σ cd o) :=
    SplicePops.congr_pops ((((SplicePops.of_fallPops (fallPops_noWit σ rfl)).append
      (SplicePops.of_fallPops (FallPops.atom _))).append (SplicePops.of_fallPops (fallPops_noWit σ rfl))).append
      (SplicePops.of_fallPops (FallPops.atom _))) (by simp [capPops, Atom.pops, Hint.pops])
  have hw := eqwT_noWit folds (lqRoot base o + 2 + 4)
  have hc := SplicePops.call (rd := rd) (σ := σ) (merkleCapName cd) [.n (lqCap o), .n (lqFlags o)]
    [.n (lqRoot base o), .n (lqRoot base o + 1)] kc
  have hm : SplicePops rd σ ([osCst (lqRoot base o + 2) (gw (2 ^ (cd + 1))),
      osMul (lqRoot base o + 2 + 1) (lqCap o) (lqRoot base o + 2), osCst (lqRoot base o + 2 + 2) (gw (2 ^ cd)),
      osMul (lqRoot base o + 2 + 3) (lqFlags o) (lqRoot base o + 2 + 2)] ++ (eqwT folds (lqRoot base o + 2 + 4)).1) []
      [] := SplicePops.of_fallPops (fallPops_noWit σ (by rw [noWit_append, hw]; rfl))
  by_cases hb : base = 1
  · have hd := SplicePops.of_fallPops (rd := rd) (σ := σ)
      (FallPops.atom (.hint (.witness "merkle_distinct" (.stack [.n (o + 4), .n (o + 5)]))))
    have hr : SplicePops rd σ [osMul (o + 6) (o + 4) (o + 4), osMul (o + 7) (o + 6) (o + 5),
        osCst (o + 5 + lqHeadLen base) (gw (ligPosCap - 1)),
        .atom (.rangeCheck (.n (o + 4)) (.n (o + 6 + lqHeadLen base)) (.n (o + 7 + lqHeadLen base))
          (.n (o + 8 + lqHeadLen base)) (.n (o + 5 + lqHeadLen base)))] [] [] :=
      SplicePops.of_fallPops (fallPops_noWit σ rfl)
    have ht : SplicePops rd σ [osCst (eqwT folds (lqRoot base o + 2 + 4)).2.2 (gw (q - 1))] [] [] :=
      SplicePops.of_fallPops (fallPops_noWit σ rfl)
    have h := (((((h0.append hd).append hr).append hc).append hm).append ht)
    refine SplicePops.congr_pops (SplicePops.congr_ks (by simpa [lqHead, hb, List.append_assoc] using h)
      (by simp)) (by simp [lqCountE, hb, Atom.pops, Hint.pops, Dest.words])
  · have hd := SplicePops.of_fallPops (rd := rd) (σ := σ)
      (FallPops.atom (.hint (.witness "merkle_distinct" (.stack [.n (o + 4)]))))
    have hr : SplicePops rd σ [osCst (o + 5 + lqHeadLen base) (gw (ligPosCap - 1)),
        .atom (.rangeCheck (.n (o + 4)) (.n (o + 6 + lqHeadLen base)) (.n (o + 7 + lqHeadLen base))
          (.n (o + 8 + lqHeadLen base)) (.n (o + 5 + lqHeadLen base)))] [] [] :=
      SplicePops.of_fallPops (fallPops_noWit σ rfl)
    have ht : SplicePops rd σ [osCst (eqwT folds (lqRoot base o + 2 + 4)).2.2 (gw 0),
        osCst ((eqwT folds (lqRoot base o + 2 + 4)).2.2 + 1) (gw (q - 1))] [] [] :=
      SplicePops.of_fallPops (fallPops_noWit σ rfl)
    have h := (((((h0.append hd).append hr).append hc).append hm).append ht)
    refine SplicePops.congr_pops (SplicePops.congr_ks (by simpa [lqHead, hb, List.append_assoc] using h)
      (by simp)) (by simp [lqCountE, hb, Atom.pops, Hint.pops, Dest.words])

/-- `level_queries`' calls after its head pop their callees' entries, the final level's last. -/
theorem lqCallsB_splice (q base folds leaf d cd mu fin : ℕ) (ko kr : List Pop)
    (kfs : List (List Pop)) (hk : kfs.length = if fin = 1 then 1 else 0) :
    SplicePops rd σ (lqCallsB q base folds leaf d cd mu fin) (ko :: kr :: kfs) (ko ++ kr ++ kfs.flatten) := by
  have h1 := ((SplicePops.call (rd := rd) (σ := σ) (oqName base folds leaf (d - cd)) (lqOqArgsV q base folds cd) []
    ko).append (SplicePops.of_fallPops (ss := [osCst (lqE q base folds cd) (gw q),
      osMul (lqE q base folds cd) (lqE q base folds cd + 1) (lqDistinct q base folds cd),
      osCst (lqE q base folds cd + 2) (gw (q - 1))]) (fallPops_noWit σ rfl))).append
    (SplicePops.call levelRepeatsName [.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)] [] kr)
  by_cases hfin : fin = 1
  · obtain ⟨kf, rfl⟩ : ∃ kf, kfs = [kf] := by
      rw [ite_eq_left hfin] at hk
      match kfs, hk with
      | [kf], _ => exact ⟨kf, rfl⟩
    have h2 := (h1.append (SplicePops.of_fallPops (ss := [osCst (lqE q base folds cd + 3) (gw q)])
      (fallPops_noWit σ rfl))).append
      (SplicePops.call (finalFoldsName mu) [.n 3, .n 2, .n (lqE q base folds cd + 3)] [] kf)
    simp only [lqCallsB, hfin, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks (by simpa [lqOqArgsV] using h2) (by simp)) (by simp)
  · obtain rfl : kfs = [] := List.length_eq_zero_iff.mp (by rw [hk, ite_eq_right hfin])
    simp only [lqCallsB, hfin, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks (by simpa [lqOqArgsV] using h1) (by simp)) (by simp)

/-- **`level_queries`' events pop the cap, its flags and the count, then its callees' entries.** -/
theorem lq_splice {q base folds leaf d cd mu fin : ℕ} (hfo : 1 ≤ folds) {fn : Fn}
    (hb : fn.body = lqBody q base folds leaf d cd mu fin) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (kc ko kr : List Pop) (kfs : List (List Pop))
    (hk : kfs.length = if fin = 1 then 1 else 0) :
    splice rd σ es (kc :: ko :: kr :: kfs) =
      capPops rd σ cd (eqEnd folds) ++ lqCountE σ base (eqEnd folds) ++ kc ++ ko ++ kr ++ kfs.flatten := by
  have h := ((((SplicePops.of_fallPops (ss := eqTreeT folds) (rd := rd) (fallPops_noWit σ (eqTreeT_noWit hfo))).append
      (lqHead_splice q base folds cd (eqEnd folds) kc)).append
      (lqCallsB_splice q base folds leaf d cd mu fin ko kr kfs hk)).append
      (SplicePops.of_fallPops (ss := lqCpB q base folds cd fin) (fallPops_noWit σ rfl))).append
      (SplicePops.of_fallPops (ss := lqPwB q base folds cd fin)
        (fallPops_noWit σ (by rw [lqPwB, noWit_append, osPowSteps_noWit]; rfl)))
  have h' := SplicePops.congr_pops (SplicePops.congr_ks h (ks' := kc :: ko :: kr :: kfs) (by simp))
    (q := capPops rd σ cd (eqEnd folds) ++ lqCountE σ base (eqEnd folds) ++ kc ++ ko ++ kr ++ kfs.flatten)
    (by simp)
  rw [splice_of_body (ys := [.ret ((lqRetsB q base folds leaf d cd mu fin).map V.n)]) (es' := [])
    (vs' := (lqRetsB q base folds leaf d cd mu fin).map V.n)
    (by rw [hb, lqBody_pre, lqPreB_split]) h' (by simp [walk, walk1, Out.seq]) rfl hw]
  exact List.append_nil _

end

/-! ## Callees that pop nothing -/

/-- **A function without witness hints in its subtree, placed by exactly `n` words, pops nothing.** -/
theorem completeAtEP_of_noWit {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {n : ℕ} (hg : NoWitG f)
    (h : CompleteAtE fs cert κ f Lin args Out n) :
    CompleteAtEP fs cert κ f Lin args Out n (fun _ ↦ []) := fun fp ↦
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨Lown, rets, Lout, ho, hw, hd, fun rd hl hm ↦ by
    obtain ⟨t, ht, -⟩ := (hr rd hl hm).relAtInT
    exact ⟨t, ht, pops_nil_of_noWitness hg ht.2.1 ht.1 rd⟩⟩

/-- Function `j`, named `g`, has neither a witness hint nor a callee, by the recursors (`noWitLR`, `calleeOkLR`). -/
private noncomputable def leafNoWitB (j : ℕ) (g : FnId) : Bool :=
  match coreProgram[j]? with
  | none => false
  | some fn => Nat.beq fn.id g && noWitLR fn.body && calleeOkLR (fun _ ↦ false) fn.body && (Data.calleesJ j).isEmpty

private theorem noWitG_of_leafB {j : ℕ} {g : FnId} (h : leafNoWitB j g = true) : NoWitG g := by
  unfold leafNoWitB at h
  rcases hj : coreProgram[j]? with _ | fn
  · rw [hj] at h; cases h
  rw [hj] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, noWitLR_eq, calleeOkLR_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨rfl, hw⟩, hc⟩, hk⟩ := h
  refine ⟨1, j, by rw [hj]; rfl, ?_⟩
  rw [noWitJ, hj]
  simp only [hw, hk, Bool.true_and, List.all_nil, Bool.and_true, List.all_eq_true]
  exact fun g' hg' ↦ absurd (hc g' hg') Bool.false_ne_true

/-- **`verify_merkle_cap` has no witness hint**, at every deployed depth. -/
theorem mc_noWit : ∀ p ∈ merkleCapNames, NoWitG p.1 := by
  intro p hp
  simp only [merkleCapNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L2») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L3») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L4») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L5») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L6») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L7») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L8») (by decide +kernel)

theorem mc_noWit_of_kind {cd : ℕ} (hK : osKindOf (merkleCapName cd) = some (.cap cd)) :
    NoWitG (merkleCapName cd) := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, decide_eq_true_eq] at he
  exact mc_noWit _ he

/-! ## The statements -/

/-- **`OqCompleteDEP` by a tree every node of which satisfies `Qn`.** -/
def OqCompleteDEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop first : FnId) (s : Oq)
    (Qn : FnId → Val → Prop) : Prop :=
  ∀ (κ : ℕ) (Lin : Main.Layout) (N cd n odd z : ℕ) (ecap eflags eeqw equeries etabs : ℕ)
    (zeros : E) (alphas : List E) (slot tie qs eb : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256), 8 ≤ κ → 1 ≤ n → n ≤ 2 ^ κ → cd ≤ 8 → odd ≤ s.base →
    2 * N + 2 < ordG → alphas.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧
      ∀ k < oqCount odd s.base N, (rows k).take z = List.replicate z 0) →
    OqStatic s cd n slot tie qs rows sibs (oqCount odd s.base N) →
    OqLinReg (RegionL Lin) s cd ecap eflags eeqw equeries etabs slot tie qs eb (oqCount odd s.base N) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Parameters.addressOfIndex ecap))
        (ofK (Parameters.addressOfIndex eflags)) (ofK (Parameters.addressOfIndex eeqw))
        (ofK (Parameters.addressOfIndex equeries)) (ofK (Parameters.addressOfIndex etabs)) alphas
        slot tie qs rows sibs eb (oqCount odd s.base N)) →
    CompleteAtEPE fs cert κ name Lin
      [ofK (Parameters.addressOfIndex ecap), ofK (Parameters.addressOfIndex eflags),
        ofK (Parameters.addressOfIndex eeqw), ofK (Parameters.addressOfIndex equeries),
        ofK (Parameters.addressOfIndex etabs), gen ^ N, gen ^ odd, gen ^ (n - 1), zeros]
      (Returns []) (oqBound fs name loop s.base N + oqRowsB fs first s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) Qn

theorem OqCompleteDEP.toDEPE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop first : FnId} {s : Oq}
    (h : OqCompleteDEP fs cert name loop first s) : OqCompleteDEPE fs cert name loop first s fun _ _ ↦ True :=
  fun κ Lin N cd n odd z ecap eflags eeqw equeries etabs zeros alphas slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 ↦
  (h κ Lin N cd n odd z ecap eflags eeqw equeries etabs zeros alphas slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11).withEvery fun _ _ _ t _ _ _ _ _ ↦ Tree.every_true t

/-- **`level_queries` at an entry of `lqTable`, placed, popping `lqPopsE`, by a tree of exactly `lqN` words.** -/
def LqAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu fin : ℕ) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ealphas ehs equeries etabs : ℕ) (alphas : List E)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    alphas.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu fin alphas hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q mu fin ealphas ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ealphas ehs equeries etabs alphas hsv eb pq mk fd) →
    CompleteAtEP fs cert κ name Lin
      [lam, ofK (addressOfIndex ealphas), if fin = 1 then ofK (addressOfIndex ehs) else 0,
        ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) (lqN fs name q base folds leaf d cd mu fin z D)
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener)

/-- **`LqAtEP` by a tree every node of which satisfies `Qn`.** -/
def LqAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu fin : ℕ) (Qn : FnId → Val → Prop) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ealphas ehs equeries etabs : ℕ) (alphas : List E)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    alphas.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu fin alphas hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q mu fin ealphas ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ealphas ehs equeries etabs alphas hsv eb pq mk fd) →
    CompleteAtEPE fs cert κ name Lin
      [lam, ofK (addressOfIndex ealphas), if fin = 1 then ofK (addressOfIndex ehs) else 0,
        ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) (lqN fs name q base folds leaf d cd mu fin z D)
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener) Qn

theorem LqAtEPE.toEP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId}
    {q base folds leaf d cd mu fin : ℕ} {Qn : FnId → Val → Prop}
    (h : LqAtEPE fs cert κ name q base folds leaf d cd mu fin Qn) :
    LqAtEP fs cert κ name q base folds leaf d cd mu fin :=
  fun Lin lam ealphas ehs equeries etabs alphas hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1
    z zeros h1 h2 h3 h4 h5 h6 ↦
  (h Lin lam ealphas ehs equeries etabs alphas hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1 z
    zeros h1 h2 h3 h4 h5 h6).toEP

/-! ## One specialization -/

/-- **`level_queries` at one specialization, placed, with its pops, by exactly `lqN` words, every node satisfying
`Qn`**, from its callees' placed statements: `Qn` at its node, and at every node of a valid tree of
`verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`. -/
theorem lq_placedEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ) {name : FnId}
    {q base folds leaf d cd mu fin : ℕ} {Qn : FnId → Val → Prop}
    (hlq : FnIs name (osParams 6) (lqBody q base folds leaf d cd mu fin))
    (hoq : OqCompleteDEPE fs cert (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd))
      (oqFirstOf (lqOqN base folds leaf d cd)) (lqOqS base folds leaf d cd) Qn)
    (hqn : ∀ σ, Qn name σ)
    (hqc : ∀ rd args rets, MeaningVerifyMerkleCap cd rd args rets → ∀ t : Tree, t.name = merkleCapName cd →
      t.Valid coreProgram rd args rets → t.Every Qn)
    (hqr : ∀ rd args rets (t : Tree), t.name = levelRepeatsName → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqf : fin = 1 → ∀ rd args rets (t : Tree), t.name = finalFoldsName mu →
      t.Valid coreProgram rd args rets → t.Every Qn)
    (hff : fin = 1 → FnIs (finalFoldsName mu) (osParams 3) (Whir.ffBody (ffLoopK mu)) ∧
      FnIs (ffLoopK mu) (osParams 4) (Whir.ffLoopBody mu (ffLoopK mu)) ∧
      1 ≤ mu ∧ finalFoldsName mu ≠ levelRepeatsName)
    (hbase : (lqOqS base folds leaf d cd).base = base) (hsf : (lqOqS base folds leaf d cd).folds = folds)
    (hb01 : base ≤ 1) (hcd8 : cd ≤ 8) (hK : osKindOf (merkleCapName cd) = some (.cap cd))
    (hpw : digitsVal (osPowDigits q) 1 = q) (hq1 : 1 ≤ q) (hqcap : q < ligPosCap) (hfin01 : fin ≤ 1)
    (hfo : 1 ≤ folds) (hfo7 : folds < 7) :
    LqAtEPE fs cert κ name q base folds leaf d cd mu fin Qn := by
  unfold LqAtEPE
  simp only [lqOqS, lqOqN] at hoq hbase hsf ⊢
  generalize hsh : (oqShapeOf (oqName base folds leaf (d - cd))).oq = s at hoq hbase hsf ⊢
  intro Lin lam ealphas ehs equeries etabs alphas hsv eb pq mk fd D slot tie qs rows sibs other opener
    capW flW r0 r1 z zeros hrl hz hst hcaps hreg hmem
  refine CompleteAtEPE.of_eq fun fp ↦ ?_
  obtain ⟨fn, hf, hps, hb⟩ := hlq
  have hnl : coreProgram.loop name = false := lq_notLoop hf hb
  obtain ⟨hD1, hDq, hOst, hslot, hrep, hfinS⟩ := hst
  obtain ⟨hcapL, hflL, hvmc, hcells⟩ := hcaps
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hreg
  have hal : alphas.length = folds := hrl.trans hsf
  obtain ⟨N, hNdef⟩ : ∃ N, N = lqIters base D := ⟨_, rfl⟩
  obtain ⟨odd, hodddef⟩ : ∃ o, o = lqOdd base D := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = q - D := ⟨_, rfl⟩
  have hcnt : oqCount odd s.base N = D := by rw [hbase, hNdef, hodddef]; exact oqCount_lq hb01 D
  have hND : N + N * base + odd = D := by
    rw [hNdef, hodddef, lqIters, lqOdd]
    have := Nat.div_add_mod D (1 + base)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]; omega
  have hoddle : odd ≤ s.base := by
    rw [hbase, hodddef, lqOdd]
    have := Nat.mod_lt D (show 0 < 1 + base by omega)
    omega
  have hcap11 : ligPosCap ≤ 2 ^ 11 := by decide
  have hκ2 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by omega) hκ
  have hNle : N ≤ D := by
    have : N * base ≥ 0 := Nat.zero_le _
    omega
  have hf7 : 2 ^ folds ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hf2 : 2 ≤ 2 ^ folds := Nat.le_self_pow (by omega) 2
  have hfs : 2 ^ (folds + 1) = 2 * 2 ^ folds := by rw [pow_succ]; ring
  set o := eqEnd folds with ho
  set oqn := oqName base folds leaf (d - cd) with hoqn
  set vmcN := merkleCapName cd with hvmcN
  set ffn := finalFoldsName mu with hffn
  set TS := 2 ^ (folds + 1) - 2 with hTS
  set tabE := fp + fs name with htabE
  set capE := tabE + TS with hcapE
  set flE := capE + 4 * 2 ^ cd with hflE
  set b := flE + 2 * 2 ^ cd with hbdef
  set ecap := capE + 2 ^ (cd + 1) with hecap
  set eflags := flE + 2 ^ cd with heflags
  set eeqw := tabE + (2 ^ folds - 2) with heeqw
  set TAB : E := ofK (addressOfIndex tabE) with hTAB
  set CAP : E := ofK (addressOfIndex capE) with hCAP
  set FL : E := ofK (addressOfIndex flE) with hFL
  set aP : E := ofK (addressOfIndex ealphas) with haP
  set hP : E := if fin = 1 then ofK (addressOfIndex ehs) else 0 with hhP
  set qP : E := ofK (addressOfIndex equeries) with hqP
  set tP : E := ofK (addressOfIndex etabs) with htP
  set tabW := eqTabW alphas folds with htabW
  have htabL : tabW.length = TS := eqTabW_length hal.ge
  set capsL : Layout := [(capE, capW), (flE, flW)] with hcapsL
  set ownL : Layout := (tabE, tabW) :: capsL with hownL
  have h2cd : 2 ^ cd ≤ 256 := by
    have : 2 ^ cd ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hcd8
    omega
  have hc1 : 2 ^ (cd + 1) = 2 * 2 ^ cd := by rw [pow_succ]; ring
  have hO : ordG = 2 ^ 64 - 1 := rfl
  have hU : u128Bound = 2 ^ 128 := rfl
  have hCAPm : ofK (addressOfIndex ecap) = CAP * gen ^ (2 ^ (cd + 1)) := by
    rw [hCAP, ofK_addr_mul_gen_pow]
  have hFLm : ofK (addressOfIndex eflags) = FL * gen ^ (2 ^ cd) := by rw [hFL, ofK_addr_mul_gen_pow]
  have hEQm : ofK (addressOfIndex eeqw) = TAB * gen ^ (2 ^ folds - 2) := by rw [hTAB, ofK_addr_mul_gen_pow]
  have hgcap : gw (2 ^ (cd + 1)) = gen ^ (2 ^ (cd + 1)) := Whir.gw_eq (by rw [hU]; omega)
  have hgfl : gw (2 ^ cd) = gen ^ (2 ^ cd) := Whir.gw_eq (by rw [hU]; omega)
  have hgeq : gw (2 ^ folds - 2) = gen ^ (2 ^ folds - 2) := Whir.gw_eq (by rw [hU]; omega)
  have hgq1 : gw (q - 1) = gen ^ (q - 1) := Whir.gw_eq (by rw [hU]; omega)
  have hgq : gw q = gen ^ q := Whir.gw_eq (by rw [hU]; omega)
  have hgK : gw (ligPosCap - 1) = gen ^ (ligPosCap - 1) := Whir.gw_eq (by rw [hU]; omega)
  have hg0 : gw 0 = gen ^ odd ∨ base = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb01 with rfl | rfl
    · left
      have : odd = 0 := by omega
      rw [this, pow_zero]; exact gw_zero_one
    · exact Or.inr rfl
  -- the callees
  set kv : Kid := ⟨vmcN, true, [CAP, FL], capsL, Returns [r0, r1]⟩ with hkv
  set ko : Kid := ⟨oqn, true, [ofK (addressOfIndex ecap), ofK (addressOfIndex eflags),
    ofK (addressOfIndex eeqw), qP, tP, gen ^ N, gen ^ odd, gen ^ (q - 1), zeros], Lin ++ ownL, Returns []⟩ with hko
  set kr : Kid := ⟨levelRepeatsName, true, [qP, gen ^ R, gen ^ (q - 1)], Lin, Returns []⟩ with hkr
  set kf : Kid := ⟨ffn, true, [qP, hP, gen ^ q], Lin, Returns []⟩ with hkf
  have hkvDP : CompleteAtEPE fs cert κ vmcN capsL [CAP, FL] (Returns [r0, r1]) (fs vmcN) (fun _ => []) Qn := by
    refine CompleteAtEP.withEvery ?_ fun rd _ hm t rets' Lout ho' hn hv ↦ ?_
    · refine completeAtEP_of_noWit (mc_noWit_of_kind hK)
        (verify_merkle_cap_completeAtE_of_kind (fs := fs) (cert := cert) hK κ [CAP, FL] [r0, r1] capsL ?_ ?_)
      · intro p hp t ht
        simp only [merkleCapSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨capE + t, Main.addr_ofK _ _, (capE, capW), List.mem_cons_self, by omega, ?_⟩
          simp only at ht ⊢; rw [hcapL]; rw [pow_add] at ht; omega
        · refine ⟨flE + t, Main.addr_ofK _ _, (flE, flW), by simp [hcapsL], by omega, ?_⟩
          simp only at ht ⊢; rw [hflL]; omega
      · intro rd _ hm
        exact hvmc rd CAP FL (hm (capE, capW) List.mem_cons_self)
          (hm (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self))
    · obtain ⟨rfl, -⟩ := ho'
      exact hqc rd _ _ (hvmc rd CAP FL (hm (capE, capW) List.mem_cons_self)
        (hm (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self))) t hn hv
  have hkoDP : CompleteAtEPE fs cert κ oqn (Lin ++ ownL)
      [ofK (addressOfIndex ecap), ofK (addressOfIndex eflags), ofK (addressOfIndex eeqw), qP, tP, gen ^ N,
        gen ^ odd, gen ^ (q - 1), zeros] (Returns [])
      (oqBound fs oqn (oqLoopOf oqn) s.base N + oqRowsB fs (oqFirstOf oqn) s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) Qn := by
    refine hoq κ (Lin ++ ownL) N cd q odd z ecap eflags eeqw equeries etabs zeros alphas slot tie qs
      (fun j ↦ eb (slot j)) rows sibs (by omega) hq1 (by omega) hcd8 hoddle (by omega) hrl
      (by rw [hcnt]; exact hz) (by rw [hcnt]; exact hOst) ?_ ?_
    · rw [hcnt]
      have hL : ∀ i, RegionL Lin i → RegionL (Lin ++ ownL) i := fun i ⟨q', hq, h1, h2⟩ ↦
        ⟨q', List.mem_append_left _ hq, h1, h2⟩
      refine ⟨fun l hl ↦ ⟨(tabE, tabW), List.mem_append_right _ List.mem_cons_self, by simp only; omega,
          by simp only; rw [htabL, hsf] at *; omega⟩, fun e he ↦ hL _ (hr3 e he), fun j hj ↦ ?_⟩
      obtain ⟨hsl, hqj, -, -⟩ := hOst.1 j hj
      obtain ⟨p1, p2, p3, p4, p5⟩ := hr4 (slot j) hsl
      refine ⟨hL _ p1, hL _ p2, hL _ p3, hL _ p4, fun i hi ↦ hL _ (p5 i hi), fun _ ↦ ⟨?_, fun e he ↦ ?_⟩⟩
      · refine ⟨(flE, flW), List.mem_append_right _ (by simp [hownL, hcapsL]),
          Nat.le_add_right_of_le (Nat.le_add_right flE _), ?_⟩
        have := lq_flag_lt (pd := s.pd) (cd := cd) hqj
        simp only [heflags]; rw [hflL]; omega
      · refine ⟨(capE, capW), List.mem_append_right _ (by simp [hownL, hcapsL]),
          Nat.le_add_right_of_le (Nat.le_add_right capE _), ?_⟩
        have := lq_cap_lt (pd := s.pd) (cd := cd) hqj he
        simp only [hecap]; rw [hcapL]; omega
    · intro rd hl hm
      obtain ⟨hmL, hmO⟩ := Main.memL_append.mp hm
      have hT : ReadsAt rd TAB tabW := hmO (tabE, tabW) List.mem_cons_self
      have hC : ReadsAt rd CAP capW := hmO (capE, capW) (by simp [hownL, hcapsL])
      have hF : ReadsAt rd FL flW := hmO (flE, flW) (by simp [hownL, hcapsL])
      obtain ⟨-, -, m3, m4⟩ := hmem rd hl hmL
      rw [hcnt]
      have hE : EqwAt rd (ofK (addressOfIndex eeqw)) alphas := by
        have hrow := eqRow_of_tab (t := folds - 1) hal.ge hT (by omega)
        have hw := eqw_of_row (rd := rd) (tab := TAB) (alphas := alphas) (by omega) (by rw [hal]; exact hrow)
        rwa [hal, ← hEQm] at hw
      refine ⟨hE, m3, fun j hj ↦ ?_⟩
      obtain ⟨hsl, hqj, -, hsb⟩ := hOst.1 j hj
      obtain ⟨n1, n2, n3, n4, n5⟩ := m4 (slot j) hsl
      obtain ⟨e1, e2, e3⟩ := hslot j hj
      obtain ⟨c1, c2, c3⟩ := hcells j hj
      rw [e1] at n1 n3; rw [e2] at n4; rw [e3] at n5
      have hnode : qwNode (oqQW qs rows sibs j) s.pd =
          climbD (merkleLeafDigest (rows j)) (qs j) (sibs j) := by
        simp only [qwNode, climbNode, oqQW]
        rw [← hsb, List.take_length]
      have hx0 := lq_cap_lt (pd := s.pd) (cd := cd) hqj (e := 0) (by omega)
      have hx1 := lq_cap_lt (pd := s.pd) (cd := cd) hqj (e := 1) (by omega)
      have hxf := lq_flag_lt (pd := s.pd) (cd := cd) hqj
      refine ⟨n1, n2, n3, n4, n5, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · show LoadHolds rd (ofK (addressOfIndex ecap)) (2 * (qs j / 2 ^ s.pd)) _
        rw [hnode, hCAPm, loadHolds_mul_gen_pow, ← c1,
          show 2 ^ (cd + 1) + 2 * (qs j / 2 ^ s.pd) = 2 * (2 ^ cd + qs j / 2 ^ s.pd) by omega,
          List.getD_eq_getElem _ _ (by rw [hcapL]; omega)]
        exact hC _ _
      · show LoadHolds rd (ofK (addressOfIndex ecap)) (2 * (qs j / 2 ^ s.pd) + 1) _
        rw [hnode, hCAPm, loadHolds_mul_gen_pow, ← c2,
          show 2 ^ (cd + 1) + (2 * (qs j / 2 ^ s.pd) + 1) =
            2 * (2 ^ cd + qs j / 2 ^ s.pd) + 1 by omega,
          List.getD_eq_getElem _ _ (by rw [hcapL]; omega)]
        exact hC _ _
      · show LoadHolds rd (ofK (addressOfIndex eflags)) (qs j / 2 ^ s.pd) 1
        rw [hFLm, loadHolds_mul_gen_pow]
        have := hF (2 ^ cd + qs j / 2 ^ s.pd) (by rw [hflL]; exact hxf)
        rw [List.getElem_eq_getD 0, c3] at this
        exact this
  have hkrDP : CompleteAtEPE fs cert κ levelRepeatsName Lin [qP, gen ^ R, gen ^ (q - 1)] (Returns [])
      (lrpN fs R) (fun _ ↦ lrpPops R other opener) Qn := by
    refine CompleteAtEP.withEvery ?_ fun rd _ _ t rets' _ _ hn hv ↦ hqr rd _ rets' t hn hv
    · refine level_repeats_completeAtEP fs cert (n := q) (by omega) (by omega)
        (fun r hr ↦ ⟨(hrep r (hRdef ▸ hr)).1, (hrep r (hRdef ▸ hr)).2.1⟩) (fun rd hl hm r hr ↦ ?_)
        (fun r hr off hoff ↦ ?_)
      · obtain ⟨ho', hp', hmo, hmr, hpe, hfe⟩ := hrep r (hRdef ▸ hr)
        obtain ⟨-, -, -, m4⟩ := hmem rd hl hm
        obtain ⟨a1, -, -, a4, a5⟩ := m4 (opener r) hp'
        obtain ⟨b1, -, -, b4, b5⟩ := m4 (other r) ho'
        rw [hmo] at a4; rw [hmr] at b4; rw [hpe] at b1; rw [hfe] at b5
        exact ⟨a4, b4, ⟨_, a1, b1⟩, _, a5, b5⟩
      · obtain ⟨ho', hp', -⟩ := hrep r (hRdef ▸ hr)
        obtain ⟨a1, -, a3, a4, -⟩ := hr4 (opener r) hp'
        obtain ⟨b1, -, b3, b4, -⟩ := hr4 (other r) ho'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl
        · exact ⟨a1, b1⟩
        · exact ⟨by rw [Nat.add_assoc, Nat.add_comm (opener r)]; exact a3,
            by rw [Nat.add_assoc, Nat.add_comm (other r)]; exact b3⟩
        · exact ⟨by rw [Nat.add_assoc, Nat.add_comm (opener r)]; exact a4,
            by rw [Nat.add_assoc, Nat.add_comm (other r)]; exact b4⟩
  have hkfDP : fin = 1 → CompleteAtEPE fs cert κ ffn Lin [qP, hP, gen ^ q] (Returns [])
      (lqFfN fs q mu fin) (fun _ ↦ []) Qn := by
    intro hfin
    obtain ⟨hf1, hf2, hmu, -⟩ := hff hfin
    obtain ⟨hlen, hfd⟩ := hfinS hfin
    have ehP : hP = ofK (addressOfIndex ehs) := by simp only [hhP, hfin, ↓reduceIte]
    rw [lqFfN, ite_eq_left hfin, ehP]
    refine CompleteAtEP.withEvery ?_ fun rd _ _ t rets' _ _ hn hv ↦ hqf hfin rd _ rets' t hn hv
    · refine final_folds_completeAtEP fs cert hf1 hf2 hmu (n := q) (by omega) hlen
        (Pos := fun k ↦ eOfNat (pq k)) (fun rd hl hm ↦ ?_) ⟨fun k hk ↦ ?_, fun c hc ↦ hr2 hfin c hc⟩
      · obtain ⟨-, m2, -, m4⟩ := hmem rd hl hm
        refine ⟨fun k hk ↦ (m4 k hk).1, fun k hk ↦ ?_, fun c hc ↦ m2 hfin c (by rw [hlen]; exact hc)⟩
        rw [← hfd k hk]; exact (m4 k hk).2.2.2.2
      · obtain ⟨a1, -, -, a4, -⟩ := hr4 k hk
        exact ⟨a1, by rw [Nat.add_assoc, Nat.add_comm k]; exact a4⟩
  -- the callees placed
  set nsK : Kid → ℕ := fun k ↦ if k.args.length = 2 then fs vmcN
    else if k.args.length = 9 then
      oqBound fs oqn (oqLoopOf oqn) s.base N + oqRowsB fs (oqFirstOf oqn) s.base z odd N
    else if k.f = levelRepeatsName then lrpN fs R else lqFfN fs q mu fin with hnsK
  have en3 : nsK kr = lrpN fs R := by simp [hnsK, hkr]
  have en4 : fin = 1 → nsK kf = lqFfN fs q mu fin := fun hfin ↦ by
    simp [hnsK, hkf, (hff hfin).2.2.2]
  obtain ⟨kfs, hkfs⟩ : ∃ l : List Kid, l = if fin = 1 then [kf] else [] := ⟨_, rfl⟩
  obtain ⟨pfs, hpfs⟩ : ∃ l : List (Reader → List Pop), l = if fin = 1 then [fun _ ↦ []] else [] :=
    ⟨_, rfl⟩
  have hKE : KidsEPE fs cert κ nsK Qn (kv :: ko :: kr :: kfs)
      ((fun _ => []) :: (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) ::
        (fun _ ↦ lrpPops R other opener) :: pfs) := by
    refine ⟨fun _ ↦ hkvDP, fun _ _ ↦ rfl, fun _ ↦ hkoDP, fun h ↦ by simp [hko] at h,
      fun _ ↦ en3 ▸ hkrDP, fun h ↦ by simp [hkr] at h, ?_⟩
    by_cases hfin : fin = 1
    · rw [hkfs, hpfs, ite_eq_left hfin, ite_eq_left hfin]
      exact ⟨fun _ ↦ en4 hfin ▸ hkfDP hfin, fun _ _ ↦ rfl, trivial⟩
    · rw [hkfs, hpfs, ite_eq_right hfin, ite_eq_right hfin]
      trivial
  obtain ⟨LK, outs, hOk, hWK, hDK, -, hKK⟩ := kidsFromInPE_of_kidsEPE (fs := fs) (cert := cert) κ nsK
    _ _ hKE b
  obtain ⟨NK, hNKd⟩ : ∃ n, n = kidsN fs nsK (kv :: ko :: kr :: kfs) := ⟨_, rfl⟩
  rw [← hNKd] at hWK hKK
  have hNK : NK = fs vmcN + ((oqBound fs oqn (oqLoopOf oqn) s.base N +
      oqRowsB fs (oqFirstOf oqn) s.base z odd N) + (lrpN fs R + lqFfN fs q mu fin)) := by
    rw [hNKd]
    by_cases hfin : fin = 1
    · rw [hkfs, ite_eq_left hfin]
      simp only [kidsN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, en3, en4 hfin]
      simp [hnsK, hkv, hko, hkr, hkf]
    · rw [hkfs, ite_eq_right hfin]
      simp only [kidsN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, en3]
      simp [hnsK, hkv, hko, hkr, lqFfN, hfin]
  have hn : lqN fs name q base folds leaf d cd mu fin z D =
      fs name + (TS + 4 * 2 ^ cd + 2 * 2 ^ cd) + NK := by
    rw [hNK, hvmcN]
    unfold lqN
    simp only [lqOqN]
    rw [← hoqn, ← hNdef, ← hodddef, ← hRdef, hbase]
    ring
  obtain ⟨o1, o2, o3, os, rfl⟩ : ∃ o1 o2 o3 os, outs = o1 :: o2 :: o3 :: os := by
    match outs, hOk with
    | o1 :: o2 :: o3 :: os, _ => exact ⟨o1, o2, o3, os, rfl⟩
  obtain ⟨ho1, ho2, ho3, hos⟩ := hOk
  obtain ⟨e11, e12⟩ := ho1 rfl
  obtain ⟨e21, e22⟩ := ho2 rfl
  obtain ⟨e31, e32⟩ := ho3 rfl
  refine ⟨fs name + (TS + 4 * 2 ^ cd + 2 * 2 ^ cd) + NK, ownL ++ LK, [r0, r1, lam ^ q], [],
    ⟨rfl, rfl⟩, ?_, ?_, hn.symm, fun rd hlow hLm ↦ ?_⟩
  · intro q' hq'
    simp only [List.nil_append, List.mem_append, hownL, hcapsL, List.mem_cons, List.not_mem_nil,
      or_false] at hq'
    rcases hq' with (rfl | rfl | rfl) | hq'
    · simp only [htabL]; omega
    · simp only; omega
    · simp only; omega
    · have := hWK q' hq'; omega
  · have hc : DisjL (ownL ++ LK) := by
      unfold DisjL
      refine List.pairwise_append.mpr ⟨?_, hDK, fun x hx y hy ↦ Or.inl ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
          List.pairwise_singleton _ _⟩⟩
        · simp only [hcapsL, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> left <;> simp only [htabL] <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          left; simp only; omega
      · have := hWK y hy
        simp only [hownL, hcapsL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [htabL] <;> omega
    simpa using hc
  -- the honest values
  have hNlt : N < ligPosCap := by omega
  obtain ⟨c1, c2, c3⟩ := rc_complete_low hlow (K := ligPosCap) (e := N) (by omega) hNlt
  rw [← gen_pow_eq_ofK] at c1
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← hgK] at c2
  have hdiv : gw q = gen ^ R * (if base = 1 then gen ^ N * gen ^ N * gen ^ odd else gen ^ N) := by
    rw [hgq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb01 with rfl | rfl
    · rw [ite_eq_right (by decide), ← pow_add]; congr 1; omega
    · rw [ite_eq_left rfl, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  set L := osPowLen q with hL
  set PV := lqPowVals lam (osPowDigits q) 1 with hPV
  set rc := rcLow rd N ligPosCap with hrc
  set L0 : List E := [lam, aP, hP, qP, zeros, tP, gw TS, TAB] with hL0
  set EV := eqVals alphas folds with hEV
  set HV := lqHV base fin folds cd q N odd R rc TAB CAP FL r0 r1 with hHV
  set σ : Val := Val.ofArgs (L0 ++ EV ++ HV ++ (PV ++ [lam ^ q])) with hσ
  have hL08 : L0.length = 8 := rfl
  have hEl : L0.length + EV.length = o := by rw [ho, ← eqVals_length alphas folds]; rfl
  have hHl : o + HV.length = lqE q base folds cd + 3 + fin + 2 := lqHV_length hb01 hfin01 _ _ _ _ _ _ _ _ _ _ _ _
  have hpl : PV.length = L := by rw [hPV, lqPowVals_length, hL, osPowLen]
  have hv8 : ∀ i < 8, σ (.n i) = L0.getD i 0 := fun i hi ↦ by
    rw [hσ, ofArgs_n, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp [hL0]; omega)]
  have p0 : σ (.n 0) = lam := hv8 0 (by omega)
  have p1 : σ (.n 1) = aP := hv8 1 (by omega)
  have p2 : σ (.n 2) = hP := hv8 2 (by omega)
  have p3 : σ (.n 3) = qP := hv8 3 (by omega)
  have p4 : σ (.n 4) = zeros := hv8 4 (by omega)
  have p5 : σ (.n 5) = tP := hv8 5 (by omega)
  have p6 : σ (.n 6) = gw TS := hv8 6 (by omega)
  have p7 : σ (.n 7) = TAB := hv8 7 (by omega)
  have hvE : ∀ j < EV.length, σ (.n (8 + j)) = EV.getD j 0 := fun j hj ↦ by
    rw [hσ, ofArgs_n, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append, hL0]; simp; omega),
      List.getD_append_right _ _ _ _ (by simp [hL0]), show 8 + j - L0.length = j by simp [hL0]]
  have hvH : (List.range HV.length).map (fun c ↦ σ (.n (o + c))) = HV := by
    refine List.ext_getElem (by simp) fun c h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hσ, ofArgs_n, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
    simp only [List.length_append, hEl, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have hvP : ∀ j < L, σ (.n (lqE q base folds cd + 3 + fin + 2 + j)) = PV.getD j 0 := fun j hj ↦ by
    rw [hσ, ofArgs_n, List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_append]; omega)]
    simp only [List.length_append]
    rw [show lqE q base folds cd + 3 + fin + 2 + j - (L0.length + EV.length + HV.length) = j by omega]
  have hvk : σ (.n (lqE q base folds cd + 3 + fin + 2 + L)) = lam ^ q := by
    rw [hσ, ofArgs_n, List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
    simp only [List.length_append]
    rw [show lqE q base folds cd + 3 + fin + 2 + L - (L0.length + EV.length + HV.length) - PV.length = 0 by omega]
    rfl
  have hpow : AllOk (fun _ _ _ ↦ True) rd σ
      (osPowSteps 0 (osPowDigits q) 0 (lqE q base folds cd + 3 + fin + 2)).1 ∧
      σ (.n (osPowSteps 0 (osPowDigits q) 0 (lqE q base folds cd + 3 + fin + 2)).2) = lam ^ q := by
    have h := lq_powSteps_complete (C := fun _ _ _ ↦ True) (rd := rd) (σ := σ) 0
      (osPowDigits q) 0 (lqE q base folds cd + 3 + fin + 2) 1 (by rw [pow_one]) (fun j hj ↦ by
        rw [p0] at hj ⊢; exact hvP j (by rw [← hpl]; exact hj))
    rw [p0, hpw] at h
    exact h
  obtain ⟨hAH, hvo, hvcap, hvo2, hvfl, hretsV, hargsO, hargsR, hargsF, hretsB, hcountE⟩ :=
    lq_vals (leaf := leaf) (d := d) (mu := mu) hb01 hfin01 p2 p3 p4 p5 p7 hvH c1 c2 c3 hdiv
  have hos' : (fin = 1 → ∃ o4, os = [o4] ∧ o4.1 = [] ∧ o4.2 = []) ∧ (¬ fin = 1 → os = []) := by
    refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
    · rw [hkfs, ite_eq_left hfin] at hos
      match os, hos with
      | [o4], h => exact ⟨o4, rfl, h.1 rfl⟩
    · rw [hkfs, ite_eq_right hfin] at hos
      match os, hos with
      | [], _ => rfl
  have hodd0 : (if base = 1 then gen ^ odd else gw 0) = gen ^ odd := by
    rcases hg0 with h | h
    · split
      · rfl
      · exact h
    · rw [ite_eq_left h]
  -- the memory
  have hLm' : MemL rd (ownL ++ LK ++ Lin) := by simpa using hLm
  have hLin : MemL rd Lin := fun q' hq' ↦ hLm' q' (List.mem_append_right _ hq')
  have hOwn : MemL rd ownL := fun q' hq' ↦ hLm' q' (List.mem_append_left _ (List.mem_append_left _ hq'))
  have hLK : MemL rd LK := fun q' hq' ↦ hLm' q' (List.mem_append_left _ (List.mem_append_right _ hq'))
  have hTr : ReadsAt rd TAB tabW := hOwn (tabE, tabW) List.mem_cons_self
  have hC : ReadsAt rd CAP capW := hOwn (capE, capW) (by simp [hownL, hcapsL])
  have hF : ReadsAt rd FL flW := hOwn (flE, flW) (by simp [hownL, hcapsL])
  have hCaps : MemL rd capsL := fun q' hq' ↦ hOwn q' (List.mem_cons_of_mem _ hq')
  obtain ⟨hmA, -, -, -⟩ := hmem rd hlow hLin
  have hretsAll : ((lqRetsB q base folds leaf d cd mu fin).map V.n).map σ = [r0, r1, lam ^ q] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hretsB
    show [σ (.n (lqE q base folds cd + 3 + fin)), σ (.n (lqE q base folds cd + 3 + fin + 1)),
      σ (.n (lqE q base folds cd + 3 + fin + 2 + L))] = _
    rw [hretsB.1, hretsB.2, hvk]
  -- the body holds
  have hholds : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False
      (fun r ↦ r = [r0, r1, lam ^ q]) := by
    rw [hb, lqBody, holdsList_flat_ret _ (lqBodyR_flat _ _ _ _ _ _ _ _)]
    refine ⟨?_, hretsAll⟩
    rw [show (lqBodyR q base folds leaf d cd mu fin).1 = lqPreB q base folds leaf d cd mu fin from rfl,
      lqPreB_split, eqTreeT_eq]
    have hET : AllOk (fun _ _ _ ↦ True) rd σ (eqTreeA folds) :=
      eqTreeA_complete hfo hal (by rw [p1]; exact hmA) (by rw [p7]; exact hTr) hvE
    rw [allOk_append, allOk_append, allOk_append, allOk_append, allOk_append]
    rw [allOk_append, allOk_append] at hAH
    obtain ⟨⟨hA1, hA2⟩, hA3⟩ := hAH
    refine ⟨⟨⟨⟨⟨?_, hET⟩, hA1⟩, hA2⟩, hA3⟩, ?_⟩
    · simp [osHeap, allOk_cons, allOk_nil, Whir.StmtOk, Atom.Holds, osCst, p6, hTS]
    · rw [lqPwB, allOk_append]
      refine ⟨hpow.1, ?_⟩
      simp only [allOk_cons, allOk_nil, and_true, Whir.StmtOk, Atom.Holds, osCp]
      rw [hpow.2, ← hvk]
  -- the walk
  have hst' := lqPreB_straight (q := q) (base := base) (leaf := leaf) (d := d) (cd := cd) (mu := mu) (fin := fin) hfo
  have hwalk : walk σ fn.body = .ret ((lqPreB q base folds leaf d cd mu fin).flatMap (Main.slEvs σ))
      ((lqRetsB q base folds leaf d cd mu fin).map V.n) := by
    rw [hb, lqBody_pre]; exact Main.walk_straight σ _ _ hst'
  set es := (lqPreB q base folds leaf d cd mu fin).flatMap (Main.slEvs σ) with hes_def
  obtain ⟨i1, i2, i3, i4⟩ := Main.straight_parts σ _ hst'
  have hal3 : allocs σ es = [TS, 4 * 2 ^ cd, 2 * 2 ^ cd] := by
    rw [i2, lqPreB_allocs hfo]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, p6, hvo, hvo2]
    rw [lp_logG_gw (by omega), lp_logG_gw (by omega), lp_logG_gw (by omega), hc1]
  have hcalls : calls es =
      ⟨vmcN, [.n (lqCap o), .n (lqFlags o)], [.n (lqRoot base o), .n (lqRoot base o + 1)], true⟩ ::
      ⟨oqn, lqOqArgsV q base folds cd, [], true⟩ ::
      ⟨levelRepeatsName, [.n 3, .n (lqE q base folds cd + 1), .n (lqE q base folds cd + 2)], [], true⟩ ::
      (lqFfCall mu fin (lqE q base folds cd + 3)).map (Main.mkCall σ) := by
    rw [i4, lqPreB_calls hfo]
    rfl
  have hes : ∀ e ∈ es, e.Holds rd σ := by
    have := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf))
      hholds
    rw [hwalk] at this
    exact fun e he => (this.1 e he).1
  have hown : ∀ i, RegionL ownL i → ownData cert fp (fp + fs name) name (allocs σ es) es i := by
    intro i ⟨q', hq', h1, h2⟩
    rw [hal3]
    simp only [hownL, hcapsL, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact Or.inl ⟨(TS, fp + fs name), by simp [bases], by simp only at h1; omega,
        by simp only [htabL] at h2 ⊢; omega⟩
    · exact Or.inl ⟨(4 * 2 ^ cd, fp + fs name + TS), by simp [bases], by simp only at h1; omega,
        by simp only at h2 ⊢; omega⟩
    · exact Or.inl ⟨(2 * 2 ^ cd, fp + fs name + TS + 4 * 2 ^ cd), by simp [bases], by simp only at h1; omega,
        by simp only at h2 ⊢; omega⟩
  have hK' := hKK rd σ (calls es) (fun i ↦ RegionL Lin i ∨ ownData cert fp (fp + fs name) name
      (allocs σ es) es i) (fun _ ↦ False) (by
      rw [hcalls]
      refine ⟨rfl, rfl, fun _ ↦ ⟨by show [σ (.n (lqCap o)), σ (.n (lqFlags o))] = _; rw [hvcap, hvfl],
          by rw [e11]; exact hretsV⟩, rfl, rfl, fun _ ↦ ⟨?_, by rw [e21]; rfl⟩, rfl, rfl,
        fun _ ↦ ⟨?_, by rw [e31]; rfl⟩, ?_⟩
      · refine hargsO.trans ?_
        rw [hodd0, hgcap, hgfl, hgeq, hgq1, ← hCAPm, ← hFLm, ← hEQm]
      · refine hargsR.trans ?_
        rw [hgq1]
      · by_cases hfin : fin = 1
        · obtain ⟨o4, rfl, e41, -⟩ := hos'.1 hfin
          rw [hkfs, ite_eq_left hfin, lqFfCall, ite_eq_left hfin]
          refine ⟨rfl, rfl, fun _ ↦ ⟨?_, by rw [e41]; rfl⟩, trivial⟩
          refine (hargsF hfin).trans ?_
          rw [hgq]
        · rw [hos'.2 hfin, hkfs, ite_eq_right hfin, lqFfCall, ite_eq_right hfin]
          trivial) hlow hLK (by
      have hkl : MemL rd (Kid.lins kfs) := by
        by_cases hfin : fin = 1
        · rw [hkfs, ite_eq_left hfin]; simpa [Kid.lins] using hLin
        · rw [hkfs, ite_eq_right hfin]; intro q' hq'; simp [Kid.lins] at hq'
      simp only [Kid.lins, List.flatMap_cons] at hkl ⊢
      exact Main.memL_append.mpr ⟨hCaps, Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLin, hOwn⟩,
        Main.memL_append.mpr ⟨hLin, hkl⟩⟩⟩) (by
      refine ⟨fun _ i hi ↦ Or.inl (Or.inr (hown i (by
          obtain ⟨q', hq', h⟩ := hi; exact ⟨q', List.mem_cons_of_mem _ hq', h⟩))), fun _ i hi ↦ ?_,
        fun _ i hi ↦ Or.inl (Or.inl hi), ?_⟩
      · obtain ⟨q', hq', h1, h2⟩ := hi
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact Or.inl (Or.inl ⟨q', hq', h1, h2⟩)
        · exact Or.inl (Or.inr (hown i ⟨q', hq', h1, h2⟩))
      · by_cases hfin : fin = 1
        · obtain ⟨o4, rfl, -, -⟩ := hos'.1 hfin
          rw [hkfs, ite_eq_left hfin]
          exact ⟨fun _ i hi ↦ Or.inl (Or.inl hi), trivial⟩
        · rw [hos'.2 hfin, hkfs, ite_eq_right hfin]
          trivial)
  have hpops : splice rd σ es ([] :: oqPops s z slot tie (oqQW qs rows sibs) odd N ::
      lrpPops R other opener :: pfs.map (· rd)) =
      lqPopsE s q z capW flW D slot tie qs rows sibs other opener := by
    have hpl' : (pfs.map (· rd)).length = if fin = 1 then 1 else 0 := by rw [hpfs]; split <;> rfl
    have hpf : (pfs.map (· rd)).flatten = [] := by rw [hpfs]; split <;> rfl
    rw [lq_splice hfo hb hwalk _ _ _ _ hpl', hpf, capPops, hc1, ← hcapL, ← hflL, words_heap_of_reads hvcap hC,
      words_heap_of_reads hvfl hF, hcountE, lqPopsE, lqCapE, hbase, ← hNdef, ← hodddef, ← hRdef]
    simp
  have hrel := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Qn)
    (R := RegionL Lin) (D := RegionL [])
    (Dk := fun i ↦ False ∨ outRegion (kv :: ko :: kr :: kfs) (o1 :: o2 :: o3 :: os) i)
    (N := NK) (fp := fp) (args := [lam, aP, hP, qP, zeros, tP]) (rets := [r0, r1, lam ^ q])
    coreProgram_wf hf (Or.inl hnl) (by rw [hps]; simp [osParams, List.range_succ, p0, p1, p2, p3, p4, p5]) hwalk
    hretsAll hes
    (by rw [hal3, i1, lqPreB_allocs hfo]; simp [bases, p7, hvcap, hvfl, hTAB, hCAP, hFL, hcapE, hflE, htabE])
    (fun q' hq' => by rw [i3, lqPreB_addrs hfo] at hq'; simp at hq')
    (by
      have hb' : fp + fs name + (allocs σ es).sum = b := by
        rw [hal3]; simp [hbdef, hflE, hcapE, htabE]; omega
      rw [hb']
      exact hK')
    (fun A' hA' => by
      rw [loadAddrs_straight σ _ hst', lqPreB_loads] at hA'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA'
      rcases eqTreeA_loads hfo x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rw [hx1, p1]
        exact ⟨ealphas + x.2, Main.addr_ofK _ _, Or.inr (Or.inl (hr1 _ (by omega)))⟩
      · rw [hx1, p7]
        exact ⟨tabE + x.2, Main.addr_ofK _ _, Or.inl (hown _ ⟨(tabE, tabW), List.mem_cons_self, by omega,
          by rw [htabL]; omega⟩)⟩)
    (fun i hi => absurd hi (by simp [RegionL])) hpops (hqn σ)
  rw [hal3, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, Nat.add_zero] at hrel
  rw [show TS + 4 * 2 ^ cd + 2 * 2 ^ cd = TS + (4 * 2 ^ cd + 2 * 2 ^ cd) by ring]
  exact hrel

/-! ## Every specialization -/

/-- Every entry of `lqTable` folds as many challenges as its `opening_queries`, by the kernel. -/
theorem lqTable_folds : ∀ e ∈ lqTable,
    (lqOqS e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1).folds = e.2.2.2.1 := by
  decide +kernel

/-- **`level_queries` is complete placed with its pops at every specialization, by exactly `lqN`
words, every node satisfying `Qn`**, its `opening_queries` placed so: `Qn` at its nodes, and at every node of a
valid tree of `verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`. -/
theorem level_queries_completeAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    {Qn : FnId → Val → Prop}
    (hOQ : ∀ p ∈ openingQueriesLoops, OqCompleteDEPE fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq Qn)
    (hqn : ∀ e ∈ lqTable, ∀ σ, Qn e.1 σ)
    (hqc : ∀ p ∈ merkleCapNames, ∀ rd args rets, MeaningVerifyMerkleCap p.2 rd args rets → ∀ t : Tree,
      t.name = p.1 → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqr : ∀ rd args rets (t : Tree), t.name = levelRepeatsName → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqf : ∀ e ∈ lqTable, e.2.2.2.2.2.2.2.2 = 1 → ∀ rd args rets (t : Tree),
      t.name = finalFoldsName e.2.2.2.2.2.2.2.1 → t.Valid coreProgram rd args rets → t.Every Qn) :
    ∀ e ∈ lqTable,
      LqAtEPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2 Qn := by
  intro e he
  obtain ⟨hoq, hbase, hb01, -, hcd8, hK, hpw, hq1, hqc', hfin01, hfo, hfo7, hF⟩ := lqTable_facts e he
  have hcm := osKindEntry_ok hK
  simp only [osKindEntryOk, decide_eq_true_eq] at hcm
  refine lq_placedEPE fs cert hκ (lqTable_ok e he) (hOQ _ (oq_mem_of_entry hoq)) (hqn e he) (hqc _ hcm)
    hqr (hqf e he) (fun hfin ↦ ?_) hbase (lqTable_folds e he) hb01 hcd8 hK hpw hq1 hqc' hfin01 hfo hfo7
  obtain ⟨hm, h1, h2⟩ := hF hfin
  exact ⟨(lq_ff_fn hm).1, (lq_ff_fn hm).2, h1, h2⟩

/-- **`level_queries` is complete placed with its pops at every specialization, by exactly `lqN`
words**, its `opening_queries` placed. -/
theorem level_queries_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hOQ : ∀ p ∈ openingQueriesLoops, OqCompleteDEP fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq) :
    ∀ e ∈ lqTable,
      LqAtEP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2 := fun e he ↦
  (level_queries_completeAtEPE fs cert hκ (fun p hp ↦ (hOQ p hp).toDEPE) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ t _ _ ↦ Tree.every_true t)
    (fun _ _ _ t _ _ ↦ Tree.every_true t) (fun _ _ _ _ _ _ t _ _ ↦ Tree.every_true t) e he).toEP

end
end LeanVM.Guest.B1
