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
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The calls and the tail of `verify_sub`

* `vsCallsT_holds`: the calls on their argument words, the bus's cursor `stream·g^11`, the index
  MLE's factors at `idx_tab` (`idxcList`), `fp_w` at `fp_tree·g^14`, the Keccak table's `g^τ` read off `dims_g`, the
  table's point copied into `rho` (`verify_sub_loop0`, from `1` while `1 + g^τ ≠ 0`), the output and input words at
  `col_eval_words·g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)` for `keccak_claims`.
* `vsTailT_holds`: the address of the batching challenge's run, `tabs`, the call of the stack size's
  `open_stacked` specialization (the dispatch on `size_sel`, the rate's selector its first
  argument), `check_opening_terminal`'s call, the deferred claim's words, and the return.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-- The cursor's offset past the eleven words read before the bus. -/
theorem word_2048 : word 2048 0 = gen ^ 11 := word_two_pow (a := 11) (by decide)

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
    σ (.n v% "fs0@2~6") = σ (.n v% "stream") * gen ^ 11 ∧
    C fn_idx% «verify_bus_gkr» ([v% "fs0@2~4", v% "fs0@2~6", v% "g_bus_mu", v% "zeta", v% "stream"].map fun i ↦ σ
        (.n i))
      ([v% "fs0@2", v% "cursor@1", v% "gkr_leaves"].map fun i ↦ σ (.n i)) ∧
    ReadsAt rd (σ (.n v% "idx_tab")) Tables.idxcList ∧
    σ (.n v% "fp_w") = σ (.n v% "fp_tree") * gen ^ (2 ^ busBits - 2) ∧
    C fn_idx% «verify_tables» ([v% "fs0@2", v% "cursor@1", 0, 1, v% "zeta", v% "g_bus_mu", v% "dims_g", v%
        "table_rows", 4,
        v% "fp_w", v% "beta", 6, v% "chi", v% "idx_tab", v% "gkr_leaves", v% "stream"].map fun i ↦ σ (.n i))
        ([v% "fs0@3", v% "cursor@2", v% "g_zc_n", v% "bc_value", v% "r_word", v% "col_eval_words"].map fun i ↦
            σ (.n i)) ∧
    LoadHolds rd (σ (.n v% "dims_g")) 6 (σ (.n v% "tau_keccak_g")) ∧
    σ (.n v% "s63#1") = 1 + σ (.n v% "tau_keccak_g") ∧ σ (.n v% "s63#2") = 1 ∧
    (σ (.n v% "s63#1") ≠ 0 → C fn_idx% «verify_sub_loop0» ([v% "s63#2", v% "tau_keccak_g", v% "rho", v% "chi"].map
        fun i ↦ σ (.n i)) []) ∧
    σ (.n v% "out_weights") = σ (.n v% "col_eval_words") * gen ^ lit% Tables.virtEval ∧
    C fn_idx% «keccak_claims» ([v% "r_word", v% "out_weights", v% "word_weights"].map fun i ↦ σ (.n i))
        ([v% "out_claim", v% "in_claim"].map fun i ↦ σ (.n i)) ∧
    C fn_idx% «verify_keccak» ([v% "fs0@3", v% "cursor@2", v% "tau_keccak_g", v% "rho", v% "word_weights",
        v% "out_claim", v% "in_claim", v% "z_vals", v% "slices", v% "stream"].map
      fun i ↦ σ (.n i)) ([v% "sp", v% "cursor@3", v% "map_first"].map fun i ↦ σ (.n i)) ∧ next := by
  rw [vsCallsT, List.flatMap_def] at h
  simp only [holdsList_append, vsPV_last] at h
  rw [Tables.tb_holdsList_range_flatten 34 _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, vsLd, vsConst, vsMul, vsAdd,
    Atom.Holds, true_and, and_true] at h
  obtain ⟨c522, m523, cG, hidx, c563, m564, cT, l571, c575, a576, c577, -, hloop, c579, m580, cC, cK,
    hn⟩ := h
  refine ⟨by rw [m523, c522, word_2048], cG, fun t ht ↦ ?_, by rw [m564, c563, vsFpwWord_eq], cT, l571,
      by rw [a576, c575, word_one],
    by rw [c577, word_one], fun h0 ↦ by simpa using hloop h0, by rw [m580, c579, vsOutWord_eq], cC,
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
theorem vsTailT_holds {m : ℕ} (hm20 : Whir.minOpenLog ≤ m) (hm32 : m ≤ 32)
    (h341 : σ (.n v% "size_sel") = gen ^ (m - Whir.minOpenLog))
    {rets : List E} (h : Stmt.HoldsList C rd σ vsTailT False (fun rs ↦ rs = rets)) :
    rets = [] ∧ (Atom.frameAddr (.n v% "sumcheck_target~1") (vRun v% "lambda_run" 12)).Holds rd σ ∧
    σ (.n v% "sumcheck_target~3") = σ (.n v% "g_squares") * gen ^ winTabAt ∧
        C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ) ∧
    C fn_idx% «check_opening_terminal» ([4, v% "zeta", v% "chi", v% "g_bus_mu", v% "g_zc_n", v% "tau_keccak_g",
        v% "kappa_base", v% "lambda", v% "col_offsets", v% "z_vals", v% "c_table", v% "point", v% "point1",
        v% "inner_total", v% "yr_at_tail", v% "sumcheck_target", v% "ood_z", v% "gmv"].map fun i ↦ σ (.n i)) [] ∧
    (∀ k < 19, ∃ w, LoadHolds rd (σ (.n v% "zeta")) k w ∧ LoadHolds rd (σ (.n v% "defer_out")) k w) ∧
    (∀ k < 4, ∃ w, LoadHolds rd (σ (.n v% "bc_point")) k w ∧ LoadHolds rd (σ (.n v% "defer_out")) (19 + k) w) ∧
    LoadHolds rd (σ (.n v% "defer_out")) 23 (σ (.n v% "bc_value")) := by
  rw [vsTailT, List.flatMap_def, List.flatMap_def] at h
  simp only [holdsList_append] at h
  rw [Tables.tb_holdsList_range_flatten 19 _ (fun _ ↦ rfl), Tables.tb_holdsList_range_flatten 4 _ (fun _ ↦ rfl)]
    at h
  simp only [vsTabsT, addrT, Stmt.HoldsList, Stmt.Holds, vsMul, vsConst, vsLd, vsCall, Atom.Holds,
    List.map_nil] at h
  obtain ⟨ha, c1978, m1979, ⟨j, hj, hj341, hc⟩, cT, hz, hb, l568, hr⟩ := h
  have h1979 : σ (.n v% "sumcheck_target~3") = σ (.n v% "g_squares") * gen ^ winTabAt := by rw
      [m1979, c1978, vsWinWord_eq]
  -- the size's arm
  have hlen : vsOpenNames.length = 13 := by rw [vsOpenNames_eq]; simp [Whir.openNames]
  have hM : Whir.minOpenLog = 20 := rfl
  have hjc : j = m - Whir.minOpenLog := by
    rw [h341] at hj341
    exact (gen_pow_inj (by omega) (by omega) (by rw [hj341, gen_pow_eq_ofK])).symm
  subst hjc
  have hname : vsOpenNames[m - Whir.minOpenLog] = Whir.openName m := by
    show _ = openStackedName (m - Whir.minOpenLog)
    simp only [vsOpenNames_eq, Whir.openNames, List.getElem_map, List.getElem_range]
  rw [hname] at hc
  refine ⟨hr.symm, ha, h1979, hc, cT, fun k hk ↦ ?_, fun k hk ↦ ?_, l568⟩
  · have := hz k hk
    simp only [and_true] at this
    exact ⟨_, this⟩
  · have := hb k hk
    simp only [and_true] at this
    exact ⟨_, this⟩

end
end LeanVM.Guest.B1.VerifySub
