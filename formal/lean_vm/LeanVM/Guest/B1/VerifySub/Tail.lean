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

* `vsCallsT_holds`: the four calls on their argument words, `tabs` four times, the index MLE's
  factors at `idx_tab` (`idxcList`), the Keccak table's `g^τ` read off `dims_g`, the output words
  and the previous and input words at `col_eval_words·g^102`.
* `vsTailT_holds`: the call of the stack size's `open_stacked` specialization (the dispatch on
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
    σ (.n 340) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_bus_gkr» ([338, 280, 192, 193, 340, 13].map fun i ↦ σ (.n i))
      ([341, 342, 343].map fun i ↦ σ (.n i)) ∧
    ReadsAt rd (σ (.n 345)) Tables.idxcList ∧
    σ (.n 382) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_tables» ([341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344, 345, 343,
      382, 380, 13].map fun i ↦ σ (.n i)) ([383, 384, 385, 386, 387, 388].map fun i ↦ σ (.n i)) ∧
    LoadHolds rd (σ (.n 49)) 6 (σ (.n 389)) ∧ σ (.n 395) = σ (.n 388) * gen ^ 102 ∧
    σ (.n 397) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_shift» ([383, 384, 389, 344, 395, 392, 393, 397].map fun i ↦ σ (.n i))
      ([398, 399, 400, 401].map fun i ↦ σ (.n i)) ∧
    σ (.n 403) = σ (.n 4) * gen ^ winTabAt ∧
    C fn_idx% «verify_keccak» ([398, 399, 389, 392, 393, 400, 401, 390, 391, 403, 13].map
      fun i ↦ σ (.n i)) ([404, 405].map fun i ↦ σ (.n i)) ∧ next := by
  rw [vsCallsT, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 34 _ (fun _ ↦ rfl)] at h
  simp only [vsTabsT, Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, vsLd, vsConst, vsMul, Atom.Holds,
    true_and, and_true] at h
  obtain ⟨c339, m340, cG, hidx, c381, m382, cT, l389, e394, m395, c396, m397, cS, c402, m403, cK, hn⟩ := h
  have h340 : σ (.n 340) = σ (.n 4) * gen ^ winTabAt := by rw [m340, c339, vsWinWord_eq]
  have h382 : σ (.n 382) = σ (.n 4) * gen ^ winTabAt := by rw [m382, c381, vsWinWord_eq]
  have h397 : σ (.n 397) = σ (.n 4) * gen ^ winTabAt := by rw [m397, c396, vsWinWord_eq]
  have h403 : σ (.n 403) = σ (.n 4) * gen ^ winTabAt := by rw [m403, c402, vsWinWord_eq]
  refine ⟨h340, cG, fun t ht ↦ ?_, h382, cT, l389, by rw [m395, e394, vsOutWord_eq], h397, cS, h403,
    cK, hn⟩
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
    (h207 : σ (.n 207) = gen ^ (m - Whir.minOpenLog))
    {rets : List E} (h : Stmt.HoldsList C rd σ vsTailT False (fun rs ↦ rs = rets)) :
    rets = [] ∧ σ (.n 1537) = σ (.n 405) * gen ∧
    σ (.n 1539) = σ (.n 4) * gen ^ winTabAt ∧ C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ) ∧
    C fn_idx% «check_opening_terminal» ([4, 193, 344, 387, 192, 385, 50, 389, 61, 1042, 204,
      390, 528, 1541, 1542, 1543, 1544, 1540, 272, 205].map fun i ↦ σ (.n i)) [] ∧
    (∀ k < 19, ∃ w, LoadHolds rd (σ (.n 193)) k w ∧ LoadHolds rd (σ (.n 5)) k w) ∧
    (∀ k < 4, ∃ w, LoadHolds rd (σ (.n 380)) k w ∧ LoadHolds rd (σ (.n 5)) (19 + k) w) ∧
    LoadHolds rd (σ (.n 5)) 23 (σ (.n 386)) := by
  rw [vsTailT, List.flatMap_def, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 19 _ (fun _ ↦ rfl), Tables.tb_holdsList_range_flatten 4 _ (fun _ ↦ rfl)]
    at h
  simp only [vsTabsT, Stmt.HoldsList, Stmt.Holds, vsMul, vsConst, vsLd, vsCall, Atom.Holds,
    List.map_nil] at h
  obtain ⟨e1536, m1537, c1538, m1539, ⟨j, hj, hj207, hc⟩, cT, hz, hb, l386, hr⟩ := h
  have h1539 : σ (.n 1539) = σ (.n 4) * gen ^ winTabAt := by rw [m1539, c1538, vsWinWord_eq]
  -- the size's arm
  have hlen : vsOpenNames.length = 11 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
  have hM : Whir.minOpenLog = 20 := rfl
  have hjc : j = m - Whir.minOpenLog := by
    rw [h207] at hj207
    exact (gen_pow_inj (by omega) (by omega) (by rw [hj207, gen_pow_eq_ofK])).symm
  subst hjc
  have hname : vsOpenNames[m - Whir.minOpenLog] = Whir.openName m := by
    show _ = openStackedName (m - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  rw [hname] at hc
  refine ⟨hr.symm, by rw [m1537, e1536, word_gen], h1539, hc, cT, fun k hk ↦ ?_,
    fun k hk ↦ ?_, l386⟩
  · have := hz k hk
    simp only [and_true] at this
    exact ⟨_, this⟩
  · have := hb k hk
    simp only [and_true] at this
    exact ⟨_, this⟩

end
end LeanVM.Guest.B1.VerifySub
