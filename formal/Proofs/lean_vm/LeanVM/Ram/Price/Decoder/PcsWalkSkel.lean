module

public import LeanVM.Ram.Decoder.PcsWalk
public import LeanVM.Ram.Price.Extractor.LinkAsmDecode
import LeanVM.Ram.Price.Decoder.LinkKit

/-!
# The decoder compiled: a leanPCS opening's skeleton

`skOpen n` (`Guest/Pcs/Skel.lean`, compiled in `Ram/Decoder/PcsWalk.lean`) within its bounds, on
the extractor's bounds of the stock skeleton's pieces (`Ram/Price/Extractor/LinkAsmDecode.lean`):
a level's closed form off the tables (`levelAt_price_le`), a fold round (`skFoldRound_price_le`),
the final level (`skFinal_price_le`), a level's tail at up to `512` queries
(`skMidTail_price_le`), the levels (`skLevels_price_le`). **`skOpen_price_le`**, and what the walk
reads of the skeleton (`OpFit`, **`skOpen_fit`**): at most `320` operations, `5` commitments and
`6` openings, each commitment of height at most `27` and row at most `96`, each opening of a
commitment among the first `6`.
-/

namespace LeanVM.Ram.Price.Dec.Pcs

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder.Pcs LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.EndToEnd.Sound (Op skGrind skRound skFolds skMidTail sqSamples)
open LeanPcs

@[expose] public section

/-! ## A level's closed form -/

theorem queryTable_price_le : Auto.LeanPcs.queryTable.c0.price ≤ 20000 := by decide +kernel

theorem foldGrindingTable_price_le : Auto.LeanPcs.foldGrindingTable.c0.price ≤ 20000 := by
  decide +kernel

/-- A level's queries, the table's entry. -/
theorem levelQueries_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) :
    Auto.LeanPcs.levelQueries.c0.price n i ≤ 33000 := by
  have hm : LeanPcs.minVariables = 16 := rfl
  have e0 := queryTable_price_le
  have e1 := getD_le LeanPcs.queryTable (i := 0) (by omega) []
  have e2 := (getD_le (LeanPcs.queryTable.getD 0 []) (i := n - LeanPcs.minVariables) (by omega)
    []).trans (nth_mono (i' := 16) (by omega))
  have e3 := (getD_le ((LeanPcs.queryTable.getD 0 []).getD (n - LeanPcs.minVariables) [])
    (i := i) (by omega) 0).trans (nth_mono (i' := 8) hi)
  rw [Auto.LeanPcs.levelQueries.c0.price_eq]
  generalize Auto.LeanPcs.queryTable.c0.price = t at *
  dl_ops
  simp only [nth_eq] at *
  link_norm
  omega

/-- A level's fold grind, the table's entry. -/
theorem levelFoldGrind_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) :
    Auto.LeanPcs.levelFoldGrind.c0.price n i ≤ 33000 := by
  have hm : LeanPcs.minVariables = 16 := rfl
  have e0 := foldGrindingTable_price_le
  have e1 := getD_le LeanPcs.foldGrindingTable (i := 0) (by omega) []
  have e2 := (getD_le (LeanPcs.foldGrindingTable.getD 0 []) (i := n - LeanPcs.minVariables)
    (by omega) []).trans (nth_mono (i' := 16) (by omega))
  have e3 := (getD_le ((LeanPcs.foldGrindingTable.getD 0 []).getD (n - LeanPcs.minVariables) [])
    (i := i) (by omega) 0).trans (nth_mono (i' := 8) hi)
  rw [Auto.LeanPcs.levelFoldGrind.c0.price_eq]
  generalize Auto.LeanPcs.foldGrindingTable.c0.price = t at *
  dl_ops
  simp only [nth_eq] at *
  link_norm
  omega

theorem levelRate_price_le {i : ℕ} (hi : i ≤ 64) : Auto.LeanPcs.levelRate.c0.price i ≤ 120 := by
  rw [Auto.LeanPcs.levelRate.c0.price_eq]
  dl_ops
  dl_omega

theorem levelVars_price_le {n i : ℕ} (hn : n ≤ 64) (hi : i ≤ 64) :
    Auto.LeanPcs.levelVars.c0.price n i ≤ 100 := by
  rw [Auto.LeanPcs.levelVars.c0.price_eq]
  dl_ops
  dl_omega

theorem levelCount_price_le {n : ℕ} (hn : n ≤ 64) :
    Auto.LeanPcs.levelCount.c0.price n ≤ 100 := by
  rw [Auto.LeanPcs.levelCount.c0.price_eq]
  dl_ops
  dl_omega

/-- **Level `i` of `2^n` words** (`levelAt`), off the two tables. -/
theorem levelAt_price_le {n i : ℕ} (hn : n ≤ 32) (hi : i ≤ 8) :
    skOpenC.lam0.price n i ≤ 66500 := by
  have e1 := levelRate_price_le (i := i) (by omega)
  have e2 := levelQueries_price_le hn hi
  have e3 := levelFoldGrind_price_le hn hi
  rw [skOpenC.lam0.price_eq]
  dl_ops
  dl_omega

/-! ## The levels' pieces -/

theorem skFoldRound_length (bits : ℕ) : (skFoldRound bits).length ≤ 4 := by
  have := skGrind_length bits
  have h2 : (skRound 3 false).length = 2 := rfl
  simp only [skFoldRound, List.length_append, List.length_cons, List.length_nil, h2]
  omega

theorem skFoldRounds_length (bits rounds : ℕ) : (skFoldRounds bits rounds).length ≤ 4 * rounds := by
  have h := Nat.mul_le_mul_left rounds (skFoldRound_length bits)
  simp only [skFoldRounds, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  omega

/-- A fold round's skeleton: its two coefficients, the grind, the challenge. -/
theorem skFoldRound_price_le {bits : ℕ} (hb : bits < 2 ^ 64) :
    Auto.LeanPcs.skFoldRound.c0.price bits ≤ 18300 := by
  have e1 := skRound_le (c := 3) (by decide) false
  have e2 := skGrind_le hb
  have e3 := skGrind_length bits
  have h2 : (skRound 3 false).length = 2 := rfl
  rw [Auto.LeanPcs.skFoldRound.c0.price_eq]
  len_simp
  rw [h2]
  link_norm
  omega

/-- A level's fold rounds' skeleton: a round's, its copies, their flattening. -/
theorem skFoldRounds_price_le {bits rounds : ℕ} (hb : bits < 2 ^ 64) (hr : rounds ≤ 8) :
    Auto.LeanPcs.skFoldRound.c0.price bits +
        List.replicate.c0.price rounds (skFoldRound bits) +
        List.flatten.c0.price (List.replicate rounds (skFoldRound bits)) ≤ 43000 := by
  have e1 := skFoldRound_price_le hb
  have e2 := replicate_le_closed (skFoldRound bits) (n := rounds) (by omega)
  have e3 := flatten_le (List.replicate rounds (skFoldRound bits))
  have e4 : (List.replicate rounds (skFoldRound bits)).flatten.length ≤ 4 * rounds :=
    skFoldRounds_length bits rounds
  rw [List.length_replicate] at e3
  generalize (List.replicate rounds (skFoldRound bits)).flatten.length = m at *
  link_norm
  omega

/-- **The final level's skeleton after its folds**, at most `512` queries and a final polynomial
of at most `2^5` words. -/
theorem skFinal_price_le {logN index A : ℕ} {level : Whir.Level} (hN : logN ≤ 64) (hA : A ≤ 64)
    (hr : level.logInvRate ≤ 64) (hq : level.queries ≤ 512) (h5 : logN - A ≤ 5) :
    Auto.LeanPcs.skFinal.c0.price logN index A level ≤ 800000 ∧
      (skFinal logN index A level).length ≤ 600 := by
  have e1 := skGrind_le (b := Whir.queryGrindingBits) (by decide)
  have e2 := skGrind_length Whir.queryGrindingBits
  have e3 := sqSamples_le (d := logN - A + level.logInvRate) (by omega) level.queries
    level.queries (by omega) (by omega)
  have e4 := sqSamples_le_fuel (logN - A + level.logInvRate) level.queries level.queries
  have e5 := replicate_le_closed Op.sample
    (n := sqSamples (logN - A + level.logInvRate) level.queries level.queries) (by omega)
  have h32 : 2 ^ (logN - A) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) h5
  have e6 := replicate_le_closed Op.read (n := 2 ^ (logN - A)) (by omega)
  have e7 := skFolds_le (k := logN - A) (by omega)
  have e8 := skFolds_length (logN - A)
  refine ⟨?_, by simp only [skFinal]; len_simp; omega⟩
  rw [Auto.LeanPcs.skFinal.c0.price_eq]
  len_simp
  generalize (skGrind Whir.queryGrindingBits).length = g at *
  generalize sqSamples (logN - A + level.logInvRate) level.queries level.queries = q at *
  dl_ops
  generalize 2 ^ (logN - A) = t at *
  link_norm
  omega

/-- **A level's tail with a next level**, at most `512` queries: the stock `skMidTail_le` holds
`256`. -/
theorem skMidTail_price_le {logN index A : ℕ} {level next : Whir.Level} (hN : logN ≤ 64)
    (hA : A ≤ 64) (hf' : next.fold ≤ 8) (hr : level.logInvRate ≤ 64)
    (hr' : next.logInvRate ≤ 64) (hq : level.queries ≤ 512) :
    Auto.LeanVM.Protocol.EndToEnd.Sound.skMidTail.c0.price logN index A level next ≤ 700000 ∧
      (skMidTail logN index A level next).length ≤ 600 := by
  have h2 : 2 ^ next.fold ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hf'
  have e1 := replicate_le_closed Op.sample (n := logN - A) (by omega)
  have e2 := skGrind_le (b := Whir.queryGrindingBits) (by decide)
  have e3 := skGrind_length Whir.queryGrindingBits
  have e4 := sqSamples_le (d := logN - A + level.logInvRate) (by omega) level.queries
    level.queries (by omega) (by omega)
  have e5 := sqSamples_le_fuel (logN - A + level.logInvRate) level.queries level.queries
  have e6 := replicate_le_closed Op.sample
    (n := sqSamples (logN - A + level.logInvRate) level.queries level.queries) (by omega)
  refine ⟨?_, by simp only [skMidTail]; len_simp; omega⟩
  rw [Auto.LeanVM.Protocol.EndToEnd.Sound.skMidTail.c0.price_eq]
  len_simp
  generalize (skGrind Whir.queryGrindingBits).length = g at *
  generalize sqSamples (logN - A + level.logInvRate) level.queries level.queries = q at *
  dl_ops
  generalize 2 ^ next.fold = t at *
  link_norm
  omega

/-! ## The levels -/

/-- The levels' shapes the bounds read: small folds, rates, query counts and fold grinds. -/
def LevelsSmall (levels : List Level) : Prop :=
  ∀ l ∈ levels, l.whir.fold ≤ 8 ∧ l.whir.logInvRate ≤ 64 ∧ l.whir.queries ≤ 512 ∧
    l.foldGrindingBits ≤ 64

theorem LevelsSmall.tail {l : Level} {ls : List Level} (h : LevelsSmall (l :: ls)) :
    LevelsSmall ls := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

/-- **The levels' skeleton**, on small shapes ending at a final polynomial of at most `2^5`
words. -/
theorem skLevels_price_le {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ) (levels : List Level),
    LevelsSmall levels → index + levels.length ≤ 64 →
      A + (levels.map (·.whir.fold)).sum ≤ 64 →
      logN - (A + (levels.map (·.whir.fold)).sum) ≤ 5 →
      Auto.LeanPcs.skLevels.c0.price logN index A levels ≤ 1000000 * levels.length + 100 ∧
        (skLevels logN index A levels).length ≤ 640 * levels.length
  | _, _, [], _, _, _, _ => by
    refine ⟨?_, by simp [skLevels]⟩
    rw [Auto.LeanPcs.skLevels.c0.price_eq]
    link_norm
    omega
  | index, A, [l], h, _, hA, hr => by
    obtain ⟨hf, hrate, hq, hb⟩ := h l List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hA hr
    have e1 := skFoldRounds_price_le (bits := l.foldGrindingBits) (rounds := l.whir.fold)
      (by omega) hf
    have e2 := skFoldRounds_length l.foldGrindingBits l.whir.fold
    obtain ⟨e3, e4⟩ := skFinal_price_le (logN := logN) (index := index) (A := A + l.whir.fold)
      (level := l.whir) hN hA hrate hq hr
    refine ⟨?_, by
      simp only [skLevels, List.length_append, List.length_cons, List.length_nil]; omega⟩
    rw [Auto.LeanPcs.skLevels.c0.price_eq]
    simp only [Closed.append_eq, List.length_cons, List.length_nil]
    dl_ops
    link_norm
    omega
  | index, A, l :: n :: rest, h, hI, hA, hr => by
    obtain ⟨hf, hrate, hq, hb⟩ := h l List.mem_cons_self
    obtain ⟨hf', hrate', -, -⟩ := h n (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.length_cons] at hI
    obtain ⟨ih1, ih2⟩ := skLevels_price_le hN (index + 1) (A + l.whir.fold) (n :: rest) h.tail
      (by simp only [List.length_cons]; omega)
      (by simp only [List.map_cons, List.sum_cons] at hA ⊢; omega)
      (by simp only [List.map_cons, List.sum_cons] at hr ⊢; omega)
    simp only [List.map_cons, List.sum_cons] at hA
    have e1 := skFoldRounds_price_le (bits := l.foldGrindingBits) (rounds := l.whir.fold)
      (by omega) hf
    have e2 := skFoldRounds_length l.foldGrindingBits l.whir.fold
    obtain ⟨e3, e4⟩ := skMidTail_price_le (logN := logN) (index := index)
      (A := A + l.whir.fold) (level := l.whir) (next := n.whir) hN (by omega) hf' hrate hrate' hq
    refine ⟨?_, by
      simp only [skLevels, List.length_append, List.length_cons] at ih2 ⊢; omega⟩
    rw [Auto.LeanPcs.skLevels.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Closed.append_eq,
      List.length_append] at ih1 ih2 ⊢
    dl_ops
    link_norm
    omega

/-! ## The opening's skeleton -/

/-- Whether the levels of `2^n` words are at most six, small, and fold down to a final polynomial
of at most `2^5` words. -/
def levelsCheck (n : ℕ) : Bool :=
  decide ((levelsOf n).length ≤ 6 ∧
    (∀ l ∈ levelsOf n, l.whir.fold ≤ 8 ∧ l.whir.logInvRate ≤ 64 ∧ l.whir.queries ≤ 512 ∧
      l.foldGrindingBits ≤ 64) ∧
    ((levelsOf n).map (·.whir.fold)).sum ≤ 64 ∧ n - ((levelsOf n).map (·.whir.fold)).sum ≤ 5)

theorem levelsCheck_all : (List.range' 16 17).all levelsCheck = true := by decide +kernel

/-- **The skeleton of an opening of `2^n` words, built**, for `16 ≤ n ≤ 32`. -/
theorem skOpen_price_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : skOpenC.price n ≤ 6500000 := by
  have hc := List.all_eq_true.mp levelsCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)
  rw [levelsCheck, decide_eq_true_eq] at hc
  obtain ⟨hlen, hsmall, hsum, hres⟩ := hc
  have hk : levelCount n ≤ 6 := by rwa [length_levelsOf] at hlen
  have e1 := levelCount_price_le (n := n) (by omega)
  have e2 := rangeLoop_le (levelCount n) [] (by omega)
  have e3 := map_le (levelAt n) (fun i ↦ skOpenC.lam0.price n i + capture 1) (c := 66500)
    (List.range (levelCount n)) fun i hi ↦ by
      have := levelAt_price_le (n := n) (i := i) h32 (by have := List.mem_range.mp hi; omega)
      link_norm
      omega
  obtain ⟨e4, -⟩ := skLevels_price_le (logN := n) (by omega) 0 0 (levelsOf n) hsmall (by omega)
    (by omega) (by omega)
  rw [List.length_range] at e3
  rw [skOpenC.price_eq]
  generalize levelCount n = k at *
  generalize (levelsOf n).length = m at *
  link_norm
  omega

/-- What the walk reads of an operation: a commitment's height at most `27` and its row at most
`96`; an opening's commitment at most the sixth. -/
def OpFit : Op → Prop
  | .commit h _ r => h ≤ 27 ∧ r ≤ 96
  | .query i _ _ => i ≤ 5
  | _ => True

/-- `OpFit`, decided. -/
def opFitB : Op → Bool
  | .commit h _ r => decide (h ≤ 27 ∧ r ≤ 96)
  | .query i _ _ => decide (i ≤ 5)
  | _ => true

theorem opFit_of_opFitB {op : Op} (h : opFitB op = true) : OpFit op := by
  cases op with
  | commit ht w r => exact of_decide_eq_true (p := ht ≤ 27 ∧ r ≤ 96) h
  | query i d c => exact of_decide_eq_true (p := i ≤ 5) h
  | _ => trivial

/-- What the walk reads of a skeleton: its length, its commitments, its openings, each
operation. -/
structure SkelFit (sk : List Op) : Prop where
  len : sk.length ≤ 320
  commits : (commitShapes sk).length ≤ 5
  queries : (queryShapes sk).length ≤ 6
  ops : ∀ op ∈ sk, OpFit op

/-- Whether the skeleton of an opening of `2^n` words fits. -/
def skOpenCheck (n : ℕ) : Bool :=
  decide ((skOpen n).length ≤ 320 ∧ (commitShapes (skOpen n)).length ≤ 5 ∧
    (queryShapes (skOpen n)).length ≤ 6) && (skOpen n).all opFitB

theorem skOpenCheck_all : (List.range' 16 17).all skOpenCheck = true := by decide +kernel

/-- **The skeleton of an opening of `2^n` words fits**, for `16 ≤ n ≤ 32`. -/
theorem skOpen_fit {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : SkelFit (skOpen n) := by
  have hc := List.all_eq_true.mp skOpenCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)
  rw [skOpenCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc
  exact ⟨h1, h2, h3, fun op hop ↦ opFit_of_opFitB (List.all_eq_true.mp h4 op hop)⟩

end

end LeanVM.Ram.Price.Dec.Pcs
