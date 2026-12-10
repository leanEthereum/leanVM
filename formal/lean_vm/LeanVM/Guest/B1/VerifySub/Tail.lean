/-
  LeanVM.Guest.B1.VerifySub.Tail

  `verify_sub`'s calls (`verify_bus_gkr`, `verify_tables`, `verify_shift`, `verify_keccak`) and
  its tail: the dispatch to `open_stacked`, the terminal, the deferred claim.
-/

module

import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Proof
import LeanVM.Guest.B1.Tables.Basic
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Bits.GPowerP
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

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
    σ (.n 588) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_bus_gkr» ([586, 362, 253, 254, 588, 25].map fun i ↦ σ (.n i))
      ([589, 590, 591].map fun i ↦ σ (.n i)) ∧
    ReadsAt rd (σ (.n 593)) Tables.idxcList ∧
    σ (.n 630) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_tables» ([589, 590, 0, 1, 254, 253, 71, 26, 4, 372, 573, 6, 592, 593, 591,
      630, 628, 25].map fun i ↦ σ (.n i)) ([631, 632, 633, 634, 635, 636].map fun i ↦ σ (.n i)) ∧
    LoadHolds rd (σ (.n 71)) 6 (σ (.n 637)) ∧
    σ (.n 642) = 1 + σ (.n 637) ∧ σ (.n 643) = 1 ∧
    (σ (.n 642) ≠ 0 → C fn_idx% «verify_sub_loop0» ([643, 637, 640, 592].map fun i ↦ σ (.n i)) []) ∧
    σ (.n 646) = σ (.n 636) * gen ^ 102 ∧
    C fn_idx% «keccak_claims» ([631, 646, 644].map fun i ↦ σ (.n i)) ([647, 648, 649].map fun i ↦ σ (.n i)) ∧
    σ (.n 651) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_keccak» ([647, 632, 637, 640, 644, 648, 649, 638, 639, 651, 25].map
      fun i ↦ σ (.n i)) ([652, 653].map fun i ↦ σ (.n i)) ∧ next := by
  rw [vsCallsT, List.flatMap_def] at h
  simp only [holdsList_append, vsPV_last] at h
  rw [Tables.tb_holdsList_range_flatten 34 _ (fun _ ↦ rfl)] at h
  simp only [vsTabsT, Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, vsLd, vsConst, vsMul, vsAdd,
    Atom.Holds, true_and, and_true] at h
  obtain ⟨c587, m588, cG, hidx, c629, m630, cT, l637, c641, a642, c643, ⟨-, hloop⟩, e645, m646,
    cC, c650, m651, cK, hn⟩ := h
  have h588 : σ (.n 588) = σ (.n 4) * gen ^ winTabAt := by rw [m588, c587, vsWinWord_eq]
  have h630 : σ (.n 630) = σ (.n 4) * gen ^ winTabAt := by rw [m630, c629, vsWinWord_eq]
  have h651 : σ (.n 651) = σ (.n 4) * gen ^ winTabAt := by rw [m651, c650, vsWinWord_eq]
  refine ⟨h588, cG, fun t ht ↦ ?_, h630, cT, l637, by rw [a642, c641, word_one],
    by rw [c643, word_one], fun h0 ↦ by simpa using hloop h0, by rw [m646, e645, vsOutWord_eq], cC,
    h651, cK, hn⟩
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
    (h278 : σ (.n 278) = gen ^ (m - Whir.minOpenLog))
    {rets : List E} (h : Stmt.HoldsList C rd σ vsTailT False (fun rs ↦ rs = rets)) :
    rets = [] ∧ (Atom.frameAddr (.n 2011) (vRun 1455 13)).Holds rd σ ∧ σ (.n 2013) = σ (.n 653) * gen ∧
    σ (.n 2015) = σ (.n 4) * gen ^ winTabAt ∧ C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ) ∧
    C fn_idx% «check_opening_terminal» ([4, 254, 592, 635, 253, 633, 72, 637, 83, 1455, 275,
      638, 941, 2017, 2018, 2019, 2020, 2016, 353, 276].map fun i ↦ σ (.n i)) [] ∧
    (∀ k < 19, ∃ w, LoadHolds rd (σ (.n 254)) k w ∧ LoadHolds rd (σ (.n 5)) k w) ∧
    (∀ k < 4, ∃ w, LoadHolds rd (σ (.n 628)) k w ∧ LoadHolds rd (σ (.n 5)) (19 + k) w) ∧
    LoadHolds rd (σ (.n 5)) 23 (σ (.n 634)) := by
  rw [vsTailT, List.flatMap_def, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 19 _ (fun _ ↦ rfl), Tables.tb_holdsList_range_flatten 4 _ (fun _ ↦ rfl)]
    at h
  simp only [vsTabsT, addrT, Stmt.HoldsList, Stmt.Holds, vsMul, vsConst, vsLd, vsCall, Atom.Holds,
    List.map_nil] at h
  obtain ⟨ha, e2012, m2013, c2014, m2015, ⟨j, hj, hj278, hc⟩, cT, hz, hb, l634, hr⟩ := h
  have h2015 : σ (.n 2015) = σ (.n 4) * gen ^ winTabAt := by rw [m2015, c2014, vsWinWord_eq]
  -- the size's arm
  have hlen : vsOpenNames.length = 11 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
  have hM : Whir.minOpenLog = 20 := rfl
  have hjc : j = m - Whir.minOpenLog := by
    rw [h278] at hj278
    exact (gen_pow_inj (by omega) (by omega) (by rw [hj278, gen_pow_eq_ofK])).symm
  subst hjc
  have hname : vsOpenNames[m - Whir.minOpenLog] = Whir.openName m := by
    show _ = openStackedName (m - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  rw [hname] at hc
  refine ⟨hr.symm, ha, by rw [m2013, e2012, word_gen], h2015, hc, cT, fun k hk ↦ ?_,
    fun k hk ↦ ?_, l634⟩
  · have := hz k hk
    simp only [and_true] at this
    exact ⟨_, this⟩
  · have := hb k hk
    simp only [and_true] at this
    exact ⟨_, this⟩

end
end LeanVM.Guest.B1.VerifySub
