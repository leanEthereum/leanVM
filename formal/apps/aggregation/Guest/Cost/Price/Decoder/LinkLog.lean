module

import Zkvm.Cost.Price.Extractor.LinkAsmRunner
import Zkvm.Cost.Price.Extractor.LinkAsmRead
public import Guest.Cost.Decoder.CompiledEntry
import Guest.Cost.Price.Decoder.LinkKit
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# The decoder compiled: the fallback logarithm

The discrete logarithm in the baby-step tables built once (`discreteLogWith discreteLogTables`,
`Zkvm/Extraction/Fast/DiscreteLog.lean`), on tables of word pairs (`WordPairs`) of at most
`2^17` entries:

* a binary search (`findLane_c0_le`): `459` a halving;
* the giant steps (`giantSteps_c0_le`): `8431` a step;
* a residue (`phResidue_c0_le`): `x^q`, at most `t` giant steps;
* the candidate (`phCandidate_c0_le`): seven residues, `125` giant steps in all, combined;
* **a logarithm** (`discreteLogWithC_le`): `dlB`, the candidate and its check.
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram Cost.Ram.Price

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open _root_.LeanVM.Parameters LeanVM.Extraction.Fast Common.Parameters
open Cost.Machine
open Cost.Machine (limbs)

@[expose] public section

/-! ## Tables of word pairs -/

/-- A table's lanes and values are words. -/
def WordPairs (T : Array (ℕ × ℕ)) : Prop := ∀ p ∈ T.toList, p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64

theorem WordPairs.getD {T : Array (ℕ × ℕ)} (hT : WordPairs T) (i : ℕ) :
    (T.getD i (0, 0)).1 < 2 ^ 64 ∧ (T.getD i (0, 0)).2 < 2 ^ 64 := by
  rw [Array.getD_eq_getD_getElem?]
  rcases h : T[i]? with _ | p
  · simp
  · exact hT p (Array.mem_toList_iff.2 (Array.mem_of_getElem? h))

theorem length_powPairsBy (b : K) : ∀ n j y, (powPairsBy b n j y).length = n
  | 0, _, _ => rfl
  | n + 1, j, y => by rw [powPairsBy, List.length_cons, length_powPairsBy b n]

theorem size_babyTable (b : K) (s : ℕ) : (babyTable b s).size = s := by
  simp [babyTable, length_powPairsBy]

theorem wordPairs_babyTable (b : K) {s : ℕ} (hs : s < 2 ^ 64) : WordPairs (babyTable b s) :=
  fun p hp ↦ by
    obtain ⟨hv, hk⟩ := (mem_babyTable b s p.1 p.2).1 hp
    exact ⟨hk ▸ UInt64.toNat_lt_size _, by omega⟩

/-! ## The search -/

/-- **A binary search of a range below `2^k`**: `459` a halving. -/
theorem findLane_c0_le {T : Array (ℕ × ℕ)} (hT : WordPairs T) (hs : T.size < 2 ^ 64) {key : ℕ}
    (hkey : key < 2 ^ 64) : ∀ (k lo hi : ℕ), hi ≤ T.size → hi - lo < 2 ^ k →
      findLane.c0.price T key lo hi ≤ 459 * k + 76
  | 0, lo, hi, hhi, hr => by
    have := Ext.op_lt_le_word (a := lo) (b := hi) (by omega)
    rw [findLane.c0.price_eq]
    simp only [show ¬ lo < hi by omega, ↓reduceDIte]
    dl_omega
  | k + 1, lo, hi, hhi, hr => by
    rw [findLane.c0.price_eq]
    by_cases hlh : lo < hi
    · have h1 := findLane_c0_le hT hs hkey k ((lo + hi) / 2 + 1) hi hhi
        (by rw [pow_succ] at hr; omega)
      have h2 := findLane_c0_le hT hs hkey k lo ((lo + hi) / 2) (by omega)
        (by rw [pow_succ] at hr; omega)
      have hg := hT.getD ((lo + hi) / 2)
      simp only [hlh, ↓reduceDIte, show hi - ((lo + hi) / 2 + 1) < hi - lo by omega,
        show (lo + hi) / 2 - lo < hi - lo by omega, ↓reduceIte]
      dl_ops; dl_omega
    · have := Ext.op_lt_le_word (a := lo) (b := hi) (by omega)
      simp only [hlh, ↓reduceDIte]
      dl_omega

/-- The search finds a table's value. -/
theorem findLane_lt {T : Array (ℕ × ℕ)} (hT : WordPairs T) {key v : ℕ}
    (h : findLane T key 0 T.size = some v) : v < 2 ^ 64 :=
  (hT _ (findLane_sound T key _ 0 T.size rfl le_rfl h)).2

/-! ## Baby-step giant-step -/

/-- The giant steps' result: a value and `s · k`. -/
theorem giantSteps_lt {T : Array (ℕ × ℕ)} (hT : WordPairs T) {c : K} {s : ℕ} :
    ∀ (n k : ℕ) (y : K) {r : ℕ}, s * (k + n) < 2 ^ 64 → giantSteps T c s n k y = some r →
      r < 2 ^ 65
  | 0, _, _, _, _, h => by simp [giantSteps] at h
  | n + 1, k, y, r, hk, h => by
    rw [giantSteps] at h
    rcases hb : babyLookup T y with _ | j
    · rw [hb] at h
      exact giantSteps_lt hT n (k + 1) (y * c)
        (by rw [show k + 1 + n = k + (n + 1) by omega]; exact hk) h
    · rw [hb] at h
      have := findLane_lt hT hb
      have : s * k ≤ s * (k + (n + 1)) := Nat.mul_le_mul_left _ (by omega)
      simp only [Option.some.injEq] at h
      omega

/-- **`n` giant steps from step `k`**, a table of at most `2^17` entries: `8431` a step. -/
theorem giantSteps_c0_le {T : Array (ℕ × ℕ)} (hT : WordPairs T) (hs : T.size < 2 ^ 17) (c : K)
    {s : ℕ} : ∀ (n k : ℕ) (y : K), s * (k + n) < 2 ^ 64 → k + n < 2 ^ 64 →
      giantSteps.c0.price T c s n k y ≤ 8431 * n + 76
  | 0, k, y, _, _ => by
    rw [giantSteps.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | n + 1, k, y, hsk, hk => by
    have hf := findLane_c0_le hT (by omega) (UInt64.toNat_lt_size y.lane) 17 0 T.size le_rfl
      (by omega)
    have ih := giantSteps_c0_le hT hs c n (k + 1) (y * c)
      (by rw [show k + 1 + n = k + (n + 1) by omega]; exact hsk) (by omega)
    have hm : s * k ≤ s * (k + (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    have hs' : s ≤ s * (k + (n + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    rw [giantSteps.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases hb : babyLookup T y with _ | j
    · simp only []
      dl_ops; dl_omega
    · have := findLane_lt hT hb
      simp only []
      dl_ops; dl_omega

/-- `a mod b`, `a` below `2^192`, `b` a word: at most `27`. -/
theorem op_mod_le {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 64) : op .modulo a b ≤ 27 := by
  have h1 := limbs_le_three ha
  have h2 := limbs_eq_one hb
  have h3 := limbs_le_three (show a / b < 2 ^ 192 from lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have h4 := limbs_le_three (show b * (a / b) < 2 ^ 192 from lt_of_le_of_lt (Nat.mul_div_le a b) ha)
  have h5 := limbs_le_three (show a - b * (a / b) < 2 ^ 192 by omega)
  have h6 : limbs b * limbs (a / b) ≤ 3 := by rw [h2]; omega
  have h7 : limbs a * limbs b ≤ 3 := by rw [h2]; omega
  simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]
  omega

/-- **A residue**, `q` and `p` words, at most `t` giant steps: `42421` and `8431` a step. -/
theorem phResidue_c0_le {q p s t : ℕ} {T : Array (ℕ × ℕ)} (hT : WordPairs T)
    (hs : T.size < 2 ^ 17) (hq : q < 2 ^ 64) (hp : p < 2 ^ 64) (hst : s * t < 2 ^ 64)
    (ht : t < 2 ^ 64) (c x : K) :
    phResidue.c0.price q p s t T c x ≤ 8431 * t + 42421 := by
  have h1 := powSq_price_le x 64 q hq le_rfl
  have h2 := giantSteps_c0_le hT hs c t 0 (x ^ q) (by simpa using hst) (by omega)
  rw [phResidue.c0.price_eq]
  split_ifs with hx
  · dl_omega
  · have h3 : (bsgs T c s t (x ^ q)).getD 0 < 2 ^ 65 := by
      unfold bsgs
      rcases hg : giantSteps T c s t 0 (x ^ q) with _ | r
      · simp
      · exact giantSteps_lt hT t 0 (x ^ q) (by simpa using hst) hg
    have h4 := Glue.op_le_wide (o := .modulo) (a := (bsgs T c s t (x ^ q)).getD 0) (b := p)
      (by omega) (by omega) (by decide) (by decide) (by decide)
    generalize op .modulo ((bsgs T c s t (x ^ q)).getD 0) p = m at *
    rcases bsgs T c s t (x ^ q) with _ | r
    all_goals (simp only []; dl_omega)

theorem phResidue_lt {q p s t : ℕ} {T : Array (ℕ × ℕ)} {c x : K} (hp : 0 < p) :
    phResidue q p s t T c x < p := by
  unfold phResidue
  split_ifs
  · exact hp
  · exact Nat.mod_lt _ hp

/-- **The residues combined**, residues below `2^64`: `519`. -/
theorem crtCombine_c0_le {r3 r5 r17 r257 r641 r65537 r6700417 : ℕ} (h3 : r3 < 2 ^ 64)
    (h5 : r5 < 2 ^ 64) (h17 : r17 < 2 ^ 64) (h257 : r257 < 2 ^ 64) (h641 : r641 < 2 ^ 64)
    (h65537 : r65537 < 2 ^ 64) (h6700417 : r6700417 < 2 ^ 64) :
    crtCombine.c0.price r3 r5 r17 r257 r641 r65537 r6700417 ≤ 519 := by
  have m (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' ha hb; omega
  have := m 12297829382473034410 r3 (by norm_num) h3
  have := m 7378697629483820646 r5 (by norm_num) h5
  have := m 1085102592571150095 r17 (by norm_num) h17
  have := m 2296870857426870240 r257 (by norm_num) h257
  have := m 16979062407938588850 r641 (by norm_num) h641
  have := m 4611615650756935680 r65537 (by norm_num) h65537
  have := m 10691053700478254925 r6700417 (by norm_num) h6700417
  rw [crtCombine.c0.price_eq]
  bound_by [Glue.op_mul_le_wide, op_mod_le]
  have a (o : Cost.Ram.Lang.PrimitiveOperation) (ho : o = .add) {x y : ℕ}
      (hxy : x + y < 2 ^ 192) :
      op o x y ≤ num := op_le_three hxy (by simp [ho])
  bound_by [a .add rfl]
  simp only [num, Glue.wide] at *
  dl_omega

/-- `g^n = x`, `n` a word: `42228`. -/
theorem logCheck_c0_le (x : K) {n : ℕ} (hn : n < 2 ^ 64) : logCheck.c0.price x n ≤ 42228 := by
  have := powSq_price_le g 64 n hn le_rfl
  rw [logCheck.c0.price_eq]
  dl_ops; dl_omega

/-- A table of the candidate's: word pairs, at most `2^17` entries. -/
def SmallTable (T : Array (ℕ × ℕ)) : Prop := WordPairs T ∧ T.size < 2 ^ 17

/-- The baby-step tables: small. -/
def TablesOK (T : DiscreteLogTables) : Prop :=
  SmallTable T.1 ∧ SmallTable T.2.1 ∧ SmallTable T.2.2.1 ∧ SmallTable T.2.2.2.1 ∧
    SmallTable T.2.2.2.2.1 ∧ SmallTable T.2.2.2.2.2.1 ∧ SmallTable T.2.2.2.2.2.2

theorem smallTable_babyTable (b : K) {s : ℕ} (hs : s < 2 ^ 17) : SmallTable (babyTable b s) :=
  ⟨wordPairs_babyTable b (by omega), by rw [size_babyTable]; exact hs⟩

theorem tablesOK_discreteLogTables : TablesOK discreteLogTables :=
  ⟨smallTable_babyTable _ (by norm_num), smallTable_babyTable _ (by norm_num),
    smallTable_babyTable _ (by norm_num), smallTable_babyTable _ (by norm_num),
    smallTable_babyTable _ (by norm_num), smallTable_babyTable _ (by norm_num),
    smallTable_babyTable _ (by norm_num)⟩

/-- **The candidate**: seven residues, `125` giant steps, combined. -/
theorem phCandidate_c0_le {T : DiscreteLogTables} (hT : TablesOK T) (x : K) :
    phCandidate.c0.price T x ≤ 1360000 := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩⟩ := hT
  have r1 := phResidue_c0_le (q := 6148914691236517205) (p := 3) (s := 3) (t := 1) a1 b1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 x
  have r2 := phResidue_c0_le (q := 3689348814741910323) (p := 5) (s := 5) (t := 1) a2 b2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 x
  have r3 := phResidue_c0_le (q := 1085102592571150095) (p := 17) (s := 17) (t := 1) a3 b3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 x
  have r4 := phResidue_c0_le (q := 71777214294589695) (p := 257) (s := 257) (t := 1) a4 b4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 x
  have r5 := phResidue_c0_le (q := 28778071877862015) (p := 641) (s := 641) (t := 1) a5 b5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 x
  have r6 := phResidue_c0_le (q := 281470681808895) (p := 65537) (s := 4096) (t := 17) a6 b6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) phStride65537 x
  have r7 := phResidue_c0_le (q := 2753074036095) (p := 6700417) (s := 65536) (t := 103) a7 b7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) phStride6700417 x
  have hc := crtCombine_c0_le
    (phResidue_lt (q := 6148914691236517205) (s := 3) (t := 1) (T := T.1) (c := 1) (x := x)
      (p := 3) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 3689348814741910323) (s := 5) (t := 1) (T := T.2.1) (c := 1) (x := x)
      (p := 5) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 1085102592571150095) (s := 17) (t := 1) (T := T.2.2.1) (c := 1) (x := x)
      (p := 17) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 71777214294589695) (s := 257) (t := 1) (T := T.2.2.2.1) (c := 1) (x := x)
      (p := 257) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 28778071877862015) (s := 641) (t := 1) (T := T.2.2.2.2.1) (c := 1)
      (x := x) (p := 641) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 281470681808895) (s := 4096) (t := 17) (T := T.2.2.2.2.2.1)
      (c := phStride65537) (x := x) (p := 65537) (by norm_num) |>.trans (by norm_num))
    (phResidue_lt (q := 2753074036095) (s := 65536) (t := 103) (T := T.2.2.2.2.2.2)
      (c := phStride6700417) (x := x) (p := 6700417) (by norm_num) |>.trans (by norm_num))
  rw [phCandidate.c0.price_eq]
  dl_ops; dl_omega

/-- **A logarithm in small tables**: `1402394`. -/
theorem discreteLogWithC_le {T : DiscreteLogTables} (hT : TablesOK T) (x : K) :
    discreteLogWithC.price T x ≤ 1402394 := by
  have h1 := phCandidate_c0_le hT x
  have h2 := logCheck_c0_le x (n := phCandidate T x) (by
    unfold phCandidate crtCombine; exact (Nat.mod_lt _ (by norm_num)).trans (by norm_num))
  rw [discreteLogWithC.price_eq]
  dl_omega

/-- The fallback logarithm's price, as the decoder passes it. -/
def dlB : ℕ := 1402481

/-- **The fallback logarithm the decoder passes, at every point**: `dlB`. -/
theorem pdl_le (x : K) : decoderFlatDC.lam0.price discreteLogTables x + capture 1 ≤ dlB := by
  have := discreteLogWithC_le tablesOK_discreteLogTables x
  rw [decoderFlatDC.lam0.price_eq, dlB]
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
