/-
  Guest.Functions.VerifySub.Tail

  `verify_sub`'s calls (`verify_bus_gkr`, `verify_tables`, `keccak_claims`, `verify_keccak`) and
  its tail: the dispatch to `open_stacked`, the terminal, the deferred claim.
-/

module

import Guest.Functions.VerifySub.Front
import Guest.Functions.VerifySub.Mid
public import Guest.Functions.VerifySub.Proof
import Guest.Functions.Tables.Basic
public import Guest.Functions.Whir.Split
public import Guest.Functions.VerifySub.Template
import Guest.Functions.Bits.GPowerP
import Mathlib.Algebra.CharP.Two

/-!
# The calls and the tail of `verify_sub`

* `vsCallsT_holds`: the calls on their argument words, `tabs` three times, the index MLE's
  factors at `idx_tab` (`idxcList`), the Keccak table's `g^τ` read off `dims_g`, the table's point
  copied into `rho` (`verify_sub_loop0`, from `1` while `1 + g^τ ≠ 0`), the output and input words
  at `col_eval_words·g^102` for `keccak_claims`.
* `vsTailT_holds`: the address of the batching challenge's run, the call of the stack size's
  `open_stacked` specialization (the dispatch on
  `size_sel`, the rate's selector its first argument), the cursor past the ring grind's nonce,
  `check_opening_terminal`'s call, the deferred claim's words, and the return.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

set_option maxRecDepth 100000 in
/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vsOutWord_eq : vsOutWord = gen ^ 102 := by
  rw [vsOutWord, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- Each index factor's word is the square of the one before. -/
theorem vsIdxWords_sq : ∀ t < 33, K.ofBits (vsIdxWords.getD (t + 1) 0) =
    K.ofBits (vsIdxWords.getD t 0) * K.ofBits (vsIdxWords.getD t 0) := by
  decide +kernel

/-- **The index MLE's factors**: word `t` is `1 + g^(2^t)`. -/
theorem vsIdxWords_eq : ∀ t < 34, word (vsIdxWords.getD t 0) 0 = 1 + gen ^ 2 ^ t := by
  intro t ht
  induction t with
  | zero =>
    rw [show vsIdxWords.getD 0 0 = 3 from rfl, word_gpow_one 0 (by norm_num) 3 (by decide), add_comm]
  | succ t ih =>
    rw [word_eOfNat, eOfNat, vsIdxWords_sq t (by omega), ofK_mul, ← eOfNat, ← word_eOfNat,
      ih (by omega), ← sq, CharTwo.add_sq, one_pow, ← pow_mul, ← pow_succ]

/-- **The calls**. -/
theorem vsCallsT_holds (h : Stmt.HoldsList C rd σ vsCallsT next kret) :
    σ (.n 604) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_bus_gkr» ([602, 378, 265, 266, 604, 25].map fun i ↦ σ (.n i))
      ([605, 606, 607].map fun i ↦ σ (.n i)) ∧
    ReadsAt rd (σ (.n 609)) Tables.idxcList ∧
    σ (.n 646) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_tables» ([605, 606, 0, 1, 266, 265, 71, 26, 4, 388, 589, 6, 608, 609, 607,
      646, 644, 25].map fun i ↦ σ (.n i)) ([647, 648, 649, 650, 651, 652].map fun i ↦ σ (.n i)) ∧
    LoadHolds rd (σ (.n 71)) 6 (σ (.n 653)) ∧
    σ (.n 658) = 1 + σ (.n 653) ∧ σ (.n 659) = 1 ∧
    (σ (.n 658) ≠ 0 → C fn_idx% «verify_sub_loop0» ([659, 653, 656, 608].map fun i ↦ σ (.n i)) []) ∧
    σ (.n 662) = σ (.n 652) * gen ^ 102 ∧
    C fn_idx% «keccak_claims» ([647, 662, 660].map fun i ↦ σ (.n i)) ([663, 664, 665].map fun i ↦ σ (.n i)) ∧
    σ (.n 667) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_keccak» ([663, 648, 653, 656, 660, 664, 665, 654, 655, 667, 25].map
      fun i ↦ σ (.n i)) ([668, 669].map fun i ↦ σ (.n i)) ∧ next := by
  rw [vsCallsT, List.flatMap_def] at h
  simp only [holdsList_append, vsPV_last] at h
  rw [Tables.tb_holdsList_range_flatten 34 _ (fun _ ↦ rfl)] at h
  simp only [vsTabsT, Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, vsLd, vsConst, vsMul, vsAdd,
    Atom.Holds, true_and, and_true] at h
  obtain ⟨c603, m604, cG, hidx, c645, m646, cT, l653, c657, a658, c659, -, hloop, e661, m662,
    cC, c666, m667, cK, hn⟩ := h
  have h604 : σ (.n 604) = σ (.n 4) * gen ^ winTabAt := by rw [m604, c603, vsWinWord_eq]
  have h646 : σ (.n 646) = σ (.n 4) * gen ^ winTabAt := by rw [m646, c645, vsWinWord_eq]
  have h667 : σ (.n 667) = σ (.n 4) * gen ^ winTabAt := by rw [m667, c666, vsWinWord_eq]
  refine ⟨h604, cG, fun t ht ↦ ?_, h646, cT, l653, by rw [a658, c657, word_one],
    by rw [c659, word_one], fun h0 ↦ by simpa using hloop h0, by rw [m662, e661, vsOutWord_eq], cC,
    h667, cK, hn⟩
  simp only [Tables.idxcList, List.length_map, List.length_range] at ht
  obtain ⟨e, l⟩ := hidx t ht
  simp only [Tables.idxcList, List.getElem_map, List.getElem_range]
  rw [← vsIdxWords_eq t ht, ← e]
  exact l

/-- `vsOpenNames` is `open_stacked`'s specializations in dispatch order. -/
theorem vsOpenNames_eq : vsOpenNames = Whir.openNames := by
  decide +kernel

/-- **The tail**: the call of the stack size's `open_stacked` on the rate's selector
(the dispatch on `size_sel = g^(m - 20)`), the terminal, the deferred claim's words, the return. -/
theorem vsTailT_holds {m : ℕ} (hm20 : Whir.minOpenLog ≤ m) (hm30 : m ≤ 30)
    (h290 : σ (.n 290) = gen ^ (m - Whir.minOpenLog))
    {rets : List E} (h : Stmt.HoldsList C rd σ vsTailT False (fun rs ↦ rs = rets)) :
    rets = [] ∧ (Atom.frameAddr (.n 2043) (vRun 1471 13)).Holds rd σ ∧ σ (.n 2045) = σ (.n 669) * gen ∧
    σ (.n 2047) = σ (.n 4) * gen ^ winTabAt ∧ C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ) ∧
    C fn_idx% «check_opening_terminal» ([4, 266, 608, 651, 265, 649, 72, 653, 83, 1471, 287,
      654, 957, 2049, 2050, 2051, 2052, 2048, 369, 288].map fun i ↦ σ (.n i)) [] ∧
    (∀ k < 19, ∃ w, LoadHolds rd (σ (.n 266)) k w ∧ LoadHolds rd (σ (.n 5)) k w) ∧
    (∀ k < 4, ∃ w, LoadHolds rd (σ (.n 644)) k w ∧ LoadHolds rd (σ (.n 5)) (19 + k) w) ∧
    LoadHolds rd (σ (.n 5)) 23 (σ (.n 650)) := by
  rw [vsTailT, List.flatMap_def, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 19 _ (fun _ ↦ rfl), Tables.tb_holdsList_range_flatten 4 _ (fun _ ↦ rfl)]
    at h
  simp only [vsTabsT, addrT, Stmt.HoldsList, Stmt.Holds, vsMul, vsConst, vsLd, vsCall, Atom.Holds,
    List.map_nil] at h
  obtain ⟨ha, e2044, m2045, c2046, m2047, ⟨j, hj, hj290, hc⟩, cT, hz, hb, l650, hr⟩ := h
  have h2047 : σ (.n 2047) = σ (.n 4) * gen ^ winTabAt := by rw [m2047, c2046, vsWinWord_eq]
  -- the size's arm
  have hlen : vsOpenNames.length = 11 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
  have hM : Whir.minOpenLog = 20 := rfl
  have hjc : j = m - Whir.minOpenLog := by
    rw [h290] at hj290
    exact (gen_pow_inj (by omega) (by omega) (by rw [hj290, gen_pow_eq_ofK])).symm
  subst hjc
  have hname : vsOpenNames[m - Whir.minOpenLog] = Whir.openName m := by
    show _ = openStackedName (m - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  rw [hname] at hc
  refine ⟨hr.symm, ha, by rw [m2045, e2044, word_gen], h2047, hc, cT, fun k hk ↦ ?_,
    fun k hk ↦ ?_, l650⟩
  · have := hz k hk
    simp only [and_true] at this
    exact ⟨_, this⟩
  · have := hb k hk
    simp only [and_true] at this
    exact ⟨_, this⟩

end
end LeanVM.Guest.Functions.VerifySub
