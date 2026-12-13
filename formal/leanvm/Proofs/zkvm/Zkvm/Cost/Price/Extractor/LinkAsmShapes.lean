module

public import Zkvm.Cost.Price.Extractor.LinkParts
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Zkvm.Cost.Price.Extractor.LinkAsmWords
public import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# The descent's shapes from the extractor's

What the descent's bound (`LinkParts.desc`) reads of its arguments, from the extractor's own
decoders, on a shape condition each (`rowsOK`, `ladderOK`) that `LinkAsmCertificates.lean` checks
over the deployed shapes:

* the words' rows (`WordsShaped`): word `i`'s rows are its root's leaves' lanes, `w` words at
  level `0`, `w/2` pairs deeper (`wordsGoD_rows_le`);
* the body's trace (`TraceShaped`): level `i` folds `fold_i` rounds, its high part at most
  `fold_i` coefficients, the final polynomial at most `2^(μ - A) + fold` (`decLevelsP_shaped`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol _root_.Pcs LeanVM.Extraction Snark.Extraction
  LeanVM.Extraction.AgreementSet.Direct Common Common.Parameters
open LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-! ## The words' rows -/

/-- The roots' rows fit their levels: width `w ≤ 2^ℓ_i` at level `0`, `w ≤ 2·2^ℓ_i` deeper. -/
def rowsOK (μ R : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, (_, w) :: ss =>
    decide ((if i = 0 then w else w / 2) ≤ 2 ^ (Whir.Sound.lvC μ R i).2.2.1) &&
      rowsOK μ R (i + 1) ss

theorem extRow_length_half : ∀ l : List K, (Verifier.extRow l).length ≤ l.length / 2
  | [] => by simp [Verifier.extRow]
  | [_] => by simp [Verifier.extRow]
  | a :: b :: l => by
    have := extRow_length_half l
    simp only [Verifier.extRow, List.length_cons]
    omega

/-- A row of word `i` of a root of width `w`. -/
theorem laneRow_size_le (d : Cost.Ram.Dict) (i : ℕ) (x : Digest256 × ℕ × ℕ × ℕ) (v : ℕ) :
    (AgreementSet.laneRow i (leavesD d x) x.2.1 x.2.2.1 v).size ≤ if i = 0 then x.2.2.1 else x.2.2.1 / 2 := by
  have hl := leafAt_leavesD_length d x v
  unfold AgreementSet.laneRow Whir.Sound.lanesOf
  split
  · simp [hl]
  · simpa [hl] using extRow_length_half (leafAt (leavesD d x) x.2.1 x.2.2.1 v)

/-- **The words' rows**, from root `i` on. -/
theorem wordsGoD_rows_le (d : Cost.Ram.Dict) (μ R : ℕ) : ∀ (i : ℕ)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)), rowsOK μ R i (roots.map rootShape) = true →
    ∀ j x, (((wordsGoD d μ R i roots).getD j #[]).getD x #[]).size ≤
      2 ^ (Whir.Sound.lvC μ R (i + j)).2.2.1
  | i, [], _, j, x => by simp [wordsGoD]
  | i, r :: rs, hok, j, x => by
    simp only [List.map_cons, rootShape, rowsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hr, hok⟩ := hok
    cases j with
    | zero =>
      simp only [wordsGoD, List.getD_cons_zero, wordArrD, AgreementSet.laneRows, Nat.add_zero]
      by_cases hx : x < 2 ^ ((Whir.Sound.lvC μ R i).1 + (Whir.Sound.lvC μ R i).2.1)
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx, ↓reduceDIte,
          Option.getD_some]
        exact (laneRow_size_le d i r x).trans hr
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]
        simp
    | succ j =>
      have := wordsGoD_rows_le d μ R (i + 1) rs hok j x
      simp only [wordsGoD, List.getD_cons_succ]
      rwa [show i + (j + 1) = i + 1 + j by omega]

/-! ## The body's trace -/

/-- The ladder fits the levels from level `i`, `A` rounds folded before: each level within
`lvC`'s rounds, the high parts and the final polynomial at most `64` coefficients. -/
def ladderOK (μ R : ℕ) : ℕ → ℕ → List Whir.Level → Bool
  | _, _, [] => true
  | i, A, [l] => decide (i < (Whir.Params.levelsOf μ R).length) &&
      decide (l.fold ≤ (Whir.Sound.lvC μ R i).2.2.1) &&
      decide (2 ^ (μ - (A + l.fold)) + l.fold ≤ 64)
  | i, A, l :: n :: r => decide (i < (Whir.Params.levelsOf μ R).length) &&
      decide (l.fold ≤ (Whir.Sound.lvC μ R i).2.2.1) && decide (l.fold ≤ 64) &&
      ladderOK μ R (i + 1) (A + l.fold) (n :: r)

private theorem decRoundsP_length' : ∀ (n : ℕ) (h : List EvP) {rs : List Verifier.FoldRound},
    decRoundsP n h = some rs → rs.length = n
  | 0, h, rs, hr => by simp only [decRoundsP, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, h, rs, hr => by
    simp only [decRoundsP] at hr
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.length_cons, decRoundsP_length' n _ h']

private theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, -, r', h', rfl⟩ := h
    rw [List.length_cons, List.length_cons, mapM_length f l h']

/-- **The cut levels' trace fits the shape.** -/
theorem decLevelsP_shaped (μ R : ℕ) : ∀ (i A : ℕ) (cfg : List Whir.Level) (h : List EvP)
    {tr : Whir.Sound.WhirTrace}, ladderOK μ R i A cfg = true → decLevelsP μ i A cfg h = some tr →
    TraceShaped μ R tr i
  | _, _, [], _, _, _, hb => by simp [decLevelsP] at hb
  | i, A, [l], h, tr, hok, hb => by
    simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hi, hf⟩, hfin⟩ := hok
    simp only [decLevelsP] at hb
    obtain ⟨rounds, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨folded, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨hi, by rw [decRoundsP_length' _ _ hr]; exact hf, ?_⟩
    rw [mapM_length _ _ hm]
    exact (List.length_take_le _ _).trans hfin
  | i, A, l :: n :: r, h, tr, hok, hb => by
    simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hi, hf⟩, h64⟩, hok⟩ := hok
    simp only [decLevelsP] at hb
    obtain ⟨rounds, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨high, hh, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨tr', ht, rfl⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨hi, by rw [decRoundsP_length' _ _ hr]; exact hf, ?_,
      decLevelsP_shaped μ R (i + 1) (A + l.fold) (n :: r) _ hok ht⟩
    unfold decHighP at hh
    rw [mapM_length _ _ hh]
    exact (List.length_take_le _ _).trans h64

end

end LeanVM.Ram.Price.Ext
