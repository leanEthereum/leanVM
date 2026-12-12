/-
  LeanVM.Guest.B1.VerifySub.Tail

  `verify_sub`'s calls (`verify_bus_gkr`, `verify_tables`, `keccak_claims`, `verify_keccak`) and
  its tail: the dispatch to `open_stacked`, the terminal, the deferred claim.
-/

module

import LeanVM.Guest.B1.VerifySub.Front
import LeanVM.Guest.B1.VerifySub.Mid
public import LeanVM.Guest.B1.VerifySub.Proof
import LeanVM.Guest.B1.Tables.Basic
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Bits.GPowerP
import Mathlib.Algebra.CharP.Two

/-!
# The calls and the tail of `verify_sub`

* `vsCallsT_holds`: the calls on their argument words, the bus's cursor `stream·g^11`, the index
  MLE's factors at `idx_tab` (`idxcList`), the Keccak table's `g^τ` read off `dims_g`, the table's
  point copied into `rho` (`verify_sub_loop0`, from `1` while `1 + g^τ ≠ 0`), the output and input
  words at `col_eval_words·g^108` for `keccak_claims`.
* `vsTailT_holds`: the address of the batching challenge's run, `tabs`, the call of the stack size's
  `open_stacked` specialization (the dispatch on `size_sel`, the rate's selector its first
  argument), `check_opening_terminal`'s call, the deferred claim's words, and the return.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

set_option maxRecDepth 100000 in
/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vsOutWord_eq : vsOutWord = gen ^ 108 := by
  rw [vsOutWord, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- The cursor's offset past the eleven words read before the bus. -/
theorem word_2048 : word 2048 0 = gen ^ 11 := by
  rw [word_eOfNat, gen_pow_eq_eOfNat (by norm_num)]
  norm_num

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
    σ (.n 657) = σ (.n 25) * gen ^ 11 ∧
    C fn_idx% «verify_bus_gkr» ([655, 657, 313, 314, 25].map fun i ↦ σ (.n i))
      ([658, 659, 660].map fun i ↦ σ (.n i)) ∧
    ReadsAt rd (σ (.n 662)) Tables.idxcList ∧
    C fn_idx% «verify_tables» ([658, 659, 0, 1, 314, 313, 119, 26, 4, 398, 654, 6, 661, 662, 660,
      697, 25].map fun i ↦ σ (.n i)) ([698, 699, 700, 701, 702, 703].map fun i ↦ σ (.n i)) ∧
    LoadHolds rd (σ (.n 119)) 6 (σ (.n 704)) ∧
    σ (.n 709) = 1 + σ (.n 704) ∧ σ (.n 710) = 1 ∧
    (σ (.n 709) ≠ 0 → C fn_idx% «verify_sub_loop0» ([710, 704, 707, 661].map fun i ↦ σ (.n i)) []) ∧
    σ (.n 713) = σ (.n 703) * gen ^ 108 ∧
    C fn_idx% «keccak_claims» ([698, 713, 711].map fun i ↦ σ (.n i)) ([714, 715, 716].map fun i ↦ σ (.n i)) ∧
    C fn_idx% «verify_keccak» ([714, 699, 704, 707, 711, 715, 716, 705, 706, 25].map
      fun i ↦ σ (.n i)) ([717, 718, 719].map fun i ↦ σ (.n i)) ∧ next := by
  rw [vsCallsT, List.flatMap_def] at h
  simp only [holdsList_append, vsPV_last] at h
  rw [Tables.tb_holdsList_range_flatten 34 _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, vsLd, vsConst, vsMul, vsAdd,
    Atom.Holds, true_and, and_true] at h
  obtain ⟨c656, m657, cG, hidx, cT, l704, c708, a709, c710, -, hloop, c712, m713, cC, cK, hn⟩ := h
  refine ⟨by rw [m657, c656, word_2048], cG, fun t ht ↦ ?_, cT, l704, by rw [a709, c708, word_one],
    by rw [c710, word_one], fun h0 ↦ by simpa using hloop h0, by rw [m713, c712, vsOutWord_eq], cC,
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
    (h338 : σ (.n 338) = gen ^ (m - Whir.minOpenLog))
    {rets : List E} (h : Stmt.HoldsList C rd σ vsTailT False (fun rs ↦ rs = rets)) :
    rets = [] ∧ (Atom.frameAddr (.n 2102) (vRun 1496 13)).Holds rd σ ∧
    σ (.n 2104) = σ (.n 4) * gen ^ winTabAt ∧ C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ) ∧
    C fn_idx% «check_opening_terminal» ([4, 314, 661, 702, 313, 700, 120, 704, 131, 1511, 335,
      705, 982, 2106, 2107, 2108, 2109, 2105, 359, 336].map fun i ↦ σ (.n i)) [] ∧
    (∀ k < 19, ∃ w, LoadHolds rd (σ (.n 314)) k w ∧ LoadHolds rd (σ (.n 5)) k w) ∧
    (∀ k < 4, ∃ w, LoadHolds rd (σ (.n 697)) k w ∧ LoadHolds rd (σ (.n 5)) (19 + k) w) ∧
    LoadHolds rd (σ (.n 5)) 23 (σ (.n 701)) := by
  rw [vsTailT, List.flatMap_def, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 19 _ (fun _ ↦ rfl), Tables.tb_holdsList_range_flatten 4 _ (fun _ ↦ rfl)]
    at h
  simp only [vsTabsT, addrT, Stmt.HoldsList, Stmt.Holds, vsMul, vsConst, vsLd, vsCall, Atom.Holds,
    List.map_nil] at h
  obtain ⟨ha, c2103, m2104, ⟨j, hj, hj338, hc⟩, cT, hz, hb, l701, hr⟩ := h
  have h2104 : σ (.n 2104) = σ (.n 4) * gen ^ winTabAt := by rw [m2104, c2103, vsWinWord_eq]
  -- the size's arm
  have hlen : vsOpenNames.length = 11 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
  have hM : Whir.minOpenLog = 20 := rfl
  have hjc : j = m - Whir.minOpenLog := by
    rw [h338] at hj338
    exact (gen_pow_inj (by omega) (by omega) (by rw [hj338, gen_pow_eq_ofK])).symm
  subst hjc
  have hname : vsOpenNames[m - Whir.minOpenLog] = Whir.openName m := by
    show _ = openStackedName (m - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  rw [hname] at hc
  refine ⟨hr.symm, ha, h2104, hc, cT, fun k hk ↦ ?_, fun k hk ↦ ?_, l701⟩
  · have := hz k hk
    simp only [and_true] at this
    exact ⟨_, this⟩
  · have := hb k hk
    simp only [and_true] at this
    exact ⟨_, this⟩

end
end LeanVM.Guest.B1.VerifySub
