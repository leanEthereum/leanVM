module

public import LeanVM.Ram.Price.Decoder.LinkWhirLevel
import LeanVM.ToMathlib.List
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a child's proof

The child proof `verify_sub` checks, off its frame (`vsPiR`, `Guest/DecodeR/Whir.lean`)
compiled, under `ReadOK` and the WHIR tables' facts (`WhirOK`: at most `256` words of an
`open_stacked` call, every dispatch fitting, the levels of each size and rate within
`B₀ + B₁·cW`): `verify_sub`'s `18` words, the size and rate, `open_stacked`'s frame, the
stream (`n` words, `n` the cursor's length), the levels' words and openings.
**`vsPiR_le`**: at most `n·(cW + 1100) + cW·(B₁ + 280) + cL + B₀ + 620000`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- **The WHIR tables' facts**, the levels within `B₀ + B₁·cW`. -/
structure WhirOK (W : Guest.Fast.WhirTabs) (B₀ B₁ : ℕ) : Prop where
  words : ∀ j, W.words.getD j 0 ≤ 256
  calls : ∀ j, ∀ c ∈ W.calls.getD j [], CallFit c
  len : ∀ j, (W.calls.getD j []).length ≤ 6
  levels : ∀ j cW, levelsM cW (W.calls.getD j []) ≤ B₀ + cW * B₁

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

theorem fwList_siteList_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : Small a) (n : ℕ) :
    Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo (siteList a n) ≤ n * (cW + 1400) + 60 := by
  have := fwList_le h fo (siteList a n) fun c hc ↦ mem_siteList_lt ha hc
  rwa [siteList, List.length_map, List.length_range] at this

theorem fwList_siteList_le_s (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {a : Array ℕ}
    (ha : SmallS a) (n : ℕ) :
    Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo (siteList a n) ≤ n * (cW + 5800) + 60 := by
  have := fwList_le_code h fo (siteList a n) fun c hc ↦ mem_siteList_code ha hc
  rwa [siteList, List.length_map, List.length_range] at this

theorem cursorLenR_val (d : Dict) (dl₀ : K → Option ℕ) (p q : E) :
    cursorLenR d dl₀ p q ≤ 2 ^ 32 := by
  unfold cursorLenR
  dsimp only
  rcases h : (dlR d dl₀ (Guest.Fast.limbQuot p q)).filter _ with _ | n
  · simp
  · have := (Option.mem_filter_iff.1 h).2
    simp only [decide_eq_true_eq] at this
    simpa using this.1

/-- **The child proof off its frame `fo`**: the stream's `n` words (`n` the cursor's length) and
the levels'. -/
theorem vsPiR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    {W : Guest.Fast.WhirTabs} {B₀ B₁ : ℕ} (hW : WhirOK W B₀ B₁) (fo : Option K) :
    vsPiRC.price T W d L dl₀ pdl₀ fo ≤
      cursorLenR d dl₀ ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 2 0)
        ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 3 0) * (cW + 1100) +
      cW * (B₁ + 280) + cL + B₀ + 620000 := by
  have hm := Guest.DecodeR.logGTR_lt d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0) (b := 11) (by omega)
  have hr := Guest.DecodeR.logGTR_lt d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 1 0) (b := 4) (by omega)
  have hn := cursorLenR_val d dl₀ ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 2 0)
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 3 0)
  have hw := hW.words (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 1 0) 4 * 11 +
      Guest.DecodeR.logGTR d ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0)
        11)
  have hlv := hW.levels (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 1 0) 4 * 11 +
      Guest.DecodeR.logGTR d ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0)
        11) cW
  have hcf := hW.calls (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 1 0) 4 * 11 +
      Guest.DecodeR.logGTR d ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0)
        11)
  have hln := hW.len (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 1 0) 4 * 11 +
      Guest.DecodeR.logGTR d ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0)
        11)
  have m0 := map_le (siteAt T.verifySubWords)
    (fun k ↦ vsPiRC.lam0.price T.verifySubWords k + capture 1) (c := 300) (List.range 18)
    fun k hk ↦ by
      have := siteAt_le_s hT.verifySubWords (k := k) (by simp at hk; omega)
      rw [vsPiRC.lam0.price_eq]; link_norm; link_omega
  have m1 := map_le (fun t ↦ (fwList d L fo (siteList T.verifySubWords 18)).toArray.getD (4 + t) 0)
    (fun t ↦ vsPiRC.lam1.price (fwList d L fo (siteList T.verifySubWords 18)).toArray t +
      capture 1) (c := 200) (List.range 9) fun t ht ↦ by
      have : t < 9 := by simpa using ht
      rw [vsPiRC.lam1.price_eq]; bound_ops; link_norm; link_omega
  have m2 := map_le (fun t ↦ (fwList d L fo (siteList T.verifySubWords 18)).toArray.getD (13 + t) 0)
    (fun t ↦ vsPiRC.lam2.price (fwList d L fo (siteList T.verifySubWords 18)).toArray t +
      capture 1) (c := 200) (List.range 5) fun t ht ↦ by
      have : t < 5 := by simpa using ht
      rw [vsPiRC.lam2.price_eq]; bound_ops; link_norm; link_omega
  have r18 := Sharp.rangeLoop_le (n := 18) (by omega) []
  have r9 := Sharp.rangeLoop_le (n := 9) (by omega) []
  have r5 := Sharp.rangeLoop_le (n := 5) (by omega) []
  rw [vsPiRC.price_eq]
  simp only [List.length_range] at m0 m1 m2
  have hfr :
      (List.map (fun t ↦ (fwList d L fo (siteList T.verifySubWords 18)).toArray.getD (4 + t) 0)
      (List.range 9)).length + (List.map (fun t ↦ (fwList d L fo (siteList T.verifySubWords
        18)).toArray.getD (13 + t) 0) (List.range 5)).length ≤ 84 := by simp
  have hfr' := frR_le h (Guest.Fast.openStackedIdx (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0) 11)) hfr
  simp only [List.length_map, List.length_range] at hfr'
  gen_apps LeanVM.Guest.DecodeR.frR
  have hlen : (fwList d L fo (siteList T.verifySubWords 18)).length = 18 := by
    rw [length_fwList, siteList, List.length_map, List.length_range]
  have hsa := siteAt_lt14 hT.osWord9 (Guest.DecodeR.logGTR d
    ((fwList d L fo (siteList T.verifySubWords 18)).toArray.getD 0 0) 11)
  have hww := Nat.mul_le_mul_right cW hw
  bound_with [fwList_siteList_le_s h (ha := hT.verifySubWords), logGTR_le h,
    cursorLenR_le h, wordsFromR_le h,
    siteAt_le hT.osWord9, fwR_le h, levelsR_le h hT, append_le]
  bound_ops
  simp only [length_wordsFromR, hlen] at *
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

/-! ## The tables' facts -/

/-- `CallFit`, decided. -/
def callFitB (c : Guest.Fast.OsCall) : Bool :=
  decide (c.sh < 2 ^ 20) && decide (c.queries ≤ 256) && decide (c.base ≤ 1) &&
    decide (c.depth ≤ 40) &&
    decide ((Guest.B1.Whir.oqShapeAt c.sh).oq.pd + c.cd ≤ c.depth) &&
    decide (6 ≤ (Guest.B1.Whir.oqShapeAt c.sh).oq.pd) &&
    decide ((Guest.B1.Whir.oqShapeAt c.sh).oq.folds ≤ 6) &&
    decide ((Guest.B1.Whir.oqShapeAt c.sh).oq.base < 2 ^ 64)

theorem callFit_of {c : Guest.Fast.OsCall} (h : callFitB c = true) : CallFit c := by
  simp only [callFitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- A level's bound is linear in the word's price. -/
theorem levelM_linear (cW : ℕ) (c : Guest.Fast.OsCall) :
    levelM cW c + cW * levelM 0 c = levelM 0 c + cW * levelM 1 c := by
  unfold levelM openedM oddM iterM iter1M iterDM loopQM queryM openM
  split_ifs <;> ring

theorem levelsM_linear (cW : ℕ) :
    ∀ cs : List Guest.Fast.OsCall,
      levelsM cW cs + cW * levelsM 0 cs = levelsM 0 cs + cW * levelsM 1 cs
  | [] => by simp only [levelsM, List.map_nil, List.sum_nil]
  | c :: cs => by
    have := levelsM_linear cW cs
    have := levelM_linear cW c
    simp only [levelsM, List.map_cons, List.sum_cons] at *
    linarith

/-- The levels of each size and rate, checked once: within `B₀ + cW·B₁`. -/
theorem levels_chk : ((List.range 44).all fun j ↦
    decide (levelsM 0 (Guest.Fast.osCallsTab.getD j []) ≤ 445231836) &&
      decide (levelsM 1 (Guest.Fast.osCallsTab.getD j []) ≤
        levelsM 0 (Guest.Fast.osCallsTab.getD j []) + 38869)) = true := by
  decide +kernel

theorem tabs_chk : (Guest.Fast.osCallsTab.flatten.all callFitB) = true ∧
    (Guest.Fast.osCallsTab.all fun l ↦ decide (l.length ≤ 6)) = true ∧
    (Guest.Fast.osWordsTab.all fun x ↦ decide (x ≤ 256)) = true ∧
    Guest.Fast.osCallsTab.length = 44 := by
  decide +kernel

/-- **The WHIR tables' facts**: the levels within `445231836 + 38869·cW`. -/
theorem whirTabs_ok : WhirOK Guest.Fast.whirTabs 445231836 38869 where
  words j := by
    show Guest.Fast.osWordsTab.toArray.getD j 0 ≤ 256
    rw [List.getD_toArray, List.getD_eq_getElem?_getD]
    rcases h : Guest.Fast.osWordsTab[j]? with _ | x
    · simp
    · exact of_decide_eq_true (List.all_eq_true.1 tabs_chk.2.2.1 x (List.mem_of_getElem? h))
  calls j c hc := by
    change c ∈ Guest.Fast.osCallsTab.toArray.getD j [] at hc
    rw [List.getD_toArray, List.getD_eq_getElem?_getD] at hc
    rcases h : Guest.Fast.osCallsTab[j]? with _ | l
    · simp [h] at hc
    · rw [h] at hc
      exact callFit_of (List.all_eq_true.1 tabs_chk.1 c
        (List.mem_flatten.2 ⟨l, List.mem_of_getElem? h, hc⟩))
  len j := by
    show (Guest.Fast.osCallsTab.toArray.getD j []).length ≤ 6
    rw [List.getD_toArray, List.getD_eq_getElem?_getD]
    rcases h : Guest.Fast.osCallsTab[j]? with _ | l
    · simp
    · exact of_decide_eq_true (List.all_eq_true.1 tabs_chk.2.1 l (List.mem_of_getElem? h))
  levels j cW := by
    show levelsM cW (Guest.Fast.osCallsTab.toArray.getD j []) ≤ 445231836 + cW * 38869
    rw [List.getD_toArray]
    have hl := levelsM_linear cW (Guest.Fast.osCallsTab.getD j [])
    by_cases hj : j < 44
    · have := List.all_eq_true.1 levels_chk j (List.mem_range.2 hj)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨h0, h1⟩ := this
      have := Nat.mul_le_mul_left cW h1
      rw [Nat.mul_add] at this
      ring_nf at *
      omega
    · rw [List.getD_eq_default _ _ (by rw [tabs_chk.2.2.2]; omega)] at hl ⊢
      simp only [levelsM, List.map_nil, List.sum_nil] at hl ⊢
      omega

end

end LeanVM.Ram.Price.Dec
